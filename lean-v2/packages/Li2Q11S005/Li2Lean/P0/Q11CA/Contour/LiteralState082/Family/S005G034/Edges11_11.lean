/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G034.Coordinates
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

def q11EdgeS005G034082F02U : Rat := ((661470132249974911806869 : Rat) / 276060572069952724405000)
def q11EdgeS005G034082F02LogArgument : Rat := ((444650079588759495291904750906267934578355583161 : Rat) / 76209439451589562229298702971681882604025000000)
def q11EdgeS005G034082F02AtanArgument : Rat := ((661470132249974911806869 : Rat) / 84305063489450000000000)
theorem q11EdgeS005G034082F02U_exact : q11EdgeS005G034082X + frequencyEdge 2 = q11EdgeS005G034082F02U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 2 + (5 : Int) * 276060572069952724405000) * (276060572069952724405000 : Int) = (661470132249974911806869 : Int) * 276060572069952724405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X + frequencyEdge 2) = N3.frac (661470132249974911806869) (276060572069952724405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082F02U = N3.frac (661470132249974911806869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (661470132249974911806869 : Int) * 276060572069952724405000 = (661470132249974911806869 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X + frequencyEdge 2) = q11EdgeS005G034082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082F02LogArgument_exact : q11EdgeS005G034082F02U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082F02LogArgument := by
  have hBridge1 : q11EdgeS005G034082F02U = N3.frac (661470132249974911806869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (661470132249974911806869 : Int) * (661470132249974911806869 : Int) * (76209439451589562229298702971681882604025000000 : Int) = (437542735858799299881643448406267934578355583161 : Int) * 276060572069952724405000 * 276060572069952724405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F02U * q11EdgeS005G034082F02U) = N3.frac (437542735858799299881643448406267934578355583161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02U ^ 2) = (q11EdgeS005G034082F02U * q11EdgeS005G034082F02U) := pow_two q11EdgeS005G034082F02U
  have hBridge8 : (q11EdgeS005G034082F02U ^ 2) = N3.frac (437542735858799299881643448406267934578355583161) (76209439451589562229298702971681882604025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16861012697890000000 : Int) * (16861012697890000000 : Int) * (3048377578063582489171948118867275304161 : Int) = (284293749198407816410452100000000000000 : Int) * 55212114413990544881 * 55212114413990544881 := by decide +kernel
  have hBridge14 : (q11EdgeS005G034082Y * q11EdgeS005G034082Y) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G034082Y ^ 2) = (q11EdgeS005G034082Y * q11EdgeS005G034082Y) := pow_two q11EdgeS005G034082Y
  have hBridge16 : (q11EdgeS005G034082Y ^ 2) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := hBridge15.trans hBridge14
  have hInt17 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((437542735858799299881643448406267934578355583161 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 76209439451589562229298702971681882604025000000) * (76209439451589562229298702971681882604025000000 : Int) = (444650079588759495291904750906267934578355583161 : Int) * 76209439451589562229298702971681882604025000000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082F02U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (444650079588759495291904750906267934578355583161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082F02LogArgument = N3.frac (444650079588759495291904750906267934578355583161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (444650079588759495291904750906267934578355583161 : Int) * 76209439451589562229298702971681882604025000000 = (444650079588759495291904750906267934578355583161 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082F02U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082F02AtanArgument_exact : q11EdgeS005G034082F02U / q11EdgeS005G034082Y = q11EdgeS005G034082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G034082F02U = N3.frac (661470132249974911806869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (661470132249974911806869 : Int) * 55212114413990544881 * (84305063489450000000000 : Int) = (661470132249974911806869 : Int) * 276060572069952724405000 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F02U / q11EdgeS005G034082Y) = N3.frac (661470132249974911806869) (84305063489450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082F02AtanArgument = N3.frac (661470132249974911806869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (661470132249974911806869 : Int) * 84305063489450000000000 = (661470132249974911806869 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082F02U / q11EdgeS005G034082Y) = q11EdgeS005G034082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082F02LogK : Int := 3
def q11EdgeS005G034082F02LogDown : Rat := ((801898584213 : Rat) / 1099511627776)
def q11EdgeS005G034082F02LogUp : Rat := ((400949292107 : Rat) / 549755813888)
def q11EdgeS005G034082F02LogY : Rat := ((-297613043563 : Rat) / 1901410211989)
theorem q11EdgeS005G034082F02LogK_exact : logRed q11EdgeS005G034082F02LogArgument = q11EdgeS005G034082F02LogK := by
  have hBridge1 : q11EdgeS005G034082F02LogArgument = N3.frac (444650079588759495291904750906267934578355583161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (76209439451589562229298702971681882604025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (31929588066954266735515043510999607310672266441 : Int) * 444650079588759495291904750906267934578355583161 + (-186295739443486898362347363791021639537960382965 : Int) * 76209439451589562229298702971681882604025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082F02LogArgument.num = (444650079588759495291904750906267934578355583161 : Int) ∧ q11EdgeS005G034082F02LogArgument.den = (76209439451589562229298702971681882604025000000 : Nat) := N3.canonical hInt2 (31929588066954266735515043510999607310672266441) (-186295739443486898362347363791021639537960382965) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 158 ≤ 444650079588759495291904750906267934578355583161 := by decide +kernel
  have hInt6 : (444650079588759495291904750906267934578355583161 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 444650079588759495291904750906267934578355583161 = 158 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 155 ≤ 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hInt9 : (76209439451589562229298702971681882604025000000 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 76209439451589562229298702971681882604025000000 = 155 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (609675515612716497834389623773455060832200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (444650079588759495291904750906267934578355583161 : Int) * 1 * (609675515612716497834389623773455060832200000000 : Int) = (444650079588759495291904750906267934578355583161 : Int) * 76209439451589562229298702971681882604025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082F02LogArgument / pow2z (3 : Int)) = N3.frac (444650079588759495291904750906267934578355583161) (609675515612716497834389623773455060832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (609675515612716497834389623773455060832200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (444650079588759495291904750906267934578355583161 : Int) * 3 ≤ (4 : Int) * 609675515612716497834389623773455060832200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G034082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (609675515612716497834389623773455060832200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 609675515612716497834389623773455060832200000000 ≤ (444650079588759495291904750906267934578355583161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G034082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (158 : Int) - 155 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 444650079588759495291904750906267934578355583161 : Int) - (Nat.log2 76209439451589562229298702971681882604025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G034082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G034082F02LogDown_exact : rdn (q11EdgeS005G034082F02LogArgument / pow2z q11EdgeS005G034082F02LogK) = q11EdgeS005G034082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G034082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G034082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F02LogArgument = N3.frac (444650079588759495291904750906267934578355583161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (609675515612716497834389623773455060832200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (444650079588759495291904750906267934578355583161 : Int) * 1 * (609675515612716497834389623773455060832200000000 : Int) = (444650079588759495291904750906267934578355583161 : Int) * 76209439451589562229298702971681882604025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F02LogArgument / pow2z q11EdgeS005G034082F02LogK) = N3.frac (444650079588759495291904750906267934578355583161) (609675515612716497834389623773455060832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (609675515612716497834389623773455060832200000000 : Nat) := by decide +kernel
  have hInt17 : (801898584213 : Int) * 609675515612716497834389623773455060832200000000 ≤ (444650079588759495291904750906267934578355583161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (444650079588759495291904750906267934578355583161 : Int) * 1099511627776 < ((801898584213 : Int)+1) * 609675515612716497834389623773455060832200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G034082F02LogArgument / pow2z q11EdgeS005G034082F02LogK)) = N3.frac (801898584213) 1099511627776 := root129_rdn_cert (801898584213 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082F02LogDown = N3.frac (801898584213) (1099511627776) := by simp only [q11EdgeS005G034082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (801898584213 : Int) * 1099511627776 = (801898584213 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G034082F02LogArgument / pow2z q11EdgeS005G034082F02LogK)) = q11EdgeS005G034082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082F02LogUp_exact : rup (q11EdgeS005G034082F02LogArgument / pow2z q11EdgeS005G034082F02LogK) = q11EdgeS005G034082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G034082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G034082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F02LogArgument = N3.frac (444650079588759495291904750906267934578355583161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (609675515612716497834389623773455060832200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (444650079588759495291904750906267934578355583161 : Int) * 1 * (609675515612716497834389623773455060832200000000 : Int) = (444650079588759495291904750906267934578355583161 : Int) * 76209439451589562229298702971681882604025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F02LogArgument / pow2z q11EdgeS005G034082F02LogK) = N3.frac (444650079588759495291904750906267934578355583161) (609675515612716497834389623773455060832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (609675515612716497834389623773455060832200000000 : Nat) := by decide +kernel
  have hInt17 : ((801898584214 : Int)-1) * 609675515612716497834389623773455060832200000000 < (444650079588759495291904750906267934578355583161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (444650079588759495291904750906267934578355583161 : Int) * 1099511627776 ≤ (801898584214 : Int) * 609675515612716497834389623773455060832200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G034082F02LogArgument / pow2z q11EdgeS005G034082F02LogK)) = N3.frac (801898584214) 1099511627776 := root129_rup_cert (801898584214 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082F02LogUp = N3.frac (400949292107) (549755813888) := by simp only [q11EdgeS005G034082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (801898584214 : Int) * 549755813888 = (400949292107 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G034082F02LogArgument / pow2z q11EdgeS005G034082F02LogK)) = q11EdgeS005G034082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082F02LogY_exact : logCoordinate q11EdgeS005G034082F02LogDown = q11EdgeS005G034082F02LogY := by
  have hBridge1 : q11EdgeS005G034082F02LogDown = N3.frac (801898584213) (1099511627776) := by simp only [q11EdgeS005G034082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((801898584213 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-297613043563 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082F02LogDown - (1 : Rat)) = N3.frac (-297613043563) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((801898584213 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1901410211989 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082F02LogDown + (1 : Rat)) = N3.frac (1901410211989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-297613043563 : Int) * 1099511627776 * (1901410211989 : Int) = (-297613043563 : Int) * 1099511627776 * (1901410211989 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082F02LogDown - (1 : Rat)) / (q11EdgeS005G034082F02LogDown + (1 : Rat))) = N3.frac (-297613043563) (1901410211989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082F02LogDown = ((q11EdgeS005G034082F02LogDown - (1 : Rat)) / (q11EdgeS005G034082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082F02LogDown = N3.frac (-297613043563) (1901410211989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-297613043563 : Int) * 1901410211989 = (-297613043563 : Int) * 1901410211989 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082F02LogDown = q11EdgeS005G034082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082F02LogH0 : Rat := ((196179501884879973729804240822293988358952681506605839117205139466878686967667757245602713840266017806008661093165675047439908 : Rat) / 194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315)
def q11EdgeS005G034082F02LogH1 : Rat := ((18207300422648657677083530429954572497634619758546386493890283243876185928228407119408945285010219497 : Rat) / 53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515)
def q11EdgeS005G034082F02LogH2 : Rat := ((3030224576814443551674377836450100971109922474684224924998319242064423943968 : Rat) / 14885570576620213041251383299057469002441916701248812112213489113877143361715)
def q11EdgeS005G034082F02LogH3 : Rat := ((119924011764479949810093517841814559744646750832925 : Rat) / 823462521376557197412979654206714815862950645578383)
def q11EdgeS005G034082F02LogH4 : Rat := ((3687830040918734757664732 : Rat) / 32538247148304485274025089)
def q11EdgeS005G034082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082F02LogP1 : Rat := ((88573523698832135734969 : Rat) / 3615360794256053919336121)
def q11EdgeS005G034082F02LogP2 : Rat := ((7845269100427577983687151187472136397809430961 : Rat) / 13070833672643765038301264352487536759729375326641)
def q11EdgeS005G034082F02LogP3 : Rat := ((694883128590437549239770831199284184592010935838628180772331398975209 : Rat) / 47255779608318136638893280314468155563307672067456546387979330520244899561)
def q11EdgeS005G034082F02LogP4 : Rat := ((61548247258123738686705045488340887312422231467630061558948485473427866658748753514625383521 : Rat) / 170846692897918095063383504981873773237562114457357254061476403553093997050486227360150665444342881)
def q11EdgeS005G034082F02LogP5 : Rat := ((5451545137139002987551421280445736966925539170464308658094693882849826208670507116197515821209437596064950836045849 : Rat) / 617672435331437290437448225343305148301292847427677493132474553921019411981272297793679780534185924604410586879618612504601)
def q11EdgeS005G034082F02LogP6 : Rat := ((482862562399634566557388453926103975947938146315443140972847864222840815694262963646604258438115016448765195376192567422243465575396593681 : Rat) / 2233108706389936223449642682066350499504723798688688255250057494803596636958460044132929871764584155764973656265632891941388017842903779234977992721)
theorem q11EdgeS005G034082F02LogH6_exact : hsum (q11EdgeS005G034082F02LogY ^ 2) 6 0 = q11EdgeS005G034082F02LogH6 := by
  have hBridge1 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge8 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082F02LogH5_exact : hsum (q11EdgeS005G034082F02LogY ^ 2) 5 1 = q11EdgeS005G034082F02LogH5 := by
  have hBridge1 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge8 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88573523698832135734969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3615360794256053919336121 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH6)) = q11EdgeS005G034082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F02LogY ^ 2) 5 0 q11EdgeS005G034082F02LogH6 q11EdgeS005G034082F02LogH5 q11EdgeS005G034082F02LogH6_exact hBridge32
theorem q11EdgeS005G034082F02LogH4_exact : hsum (q11EdgeS005G034082F02LogY ^ 2) 4 2 = q11EdgeS005G034082F02LogH4 := by
  have hBridge1 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge8 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F02LogH4 = N3.frac (3687830040918734757664732) (32538247148304485274025089) := by simp only [q11EdgeS005G034082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88573523698832135734969 : Int) * (1 : Int) * (3615360794256053919336121 : Int) = (8052138518075648703179 : Int) * 3615360794256053919336121 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH5) = N3.frac (8052138518075648703179) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32538247148304485274025089 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3615360794256053919336121 + (8052138518075648703179 : Int) * 9) * (32538247148304485274025089 : Int) = (3687830040918734757664732 : Int) * 9 * 3615360794256053919336121 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH5)) = N3.frac (3687830040918734757664732) (32538247148304485274025089) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32538247148304485274025089 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32538247148304485274025089 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3687830040918734757664732 : Int) * 32538247148304485274025089 = (3687830040918734757664732 : Int) * 32538247148304485274025089 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH5)) = q11EdgeS005G034082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F02LogY ^ 2) 4 1 q11EdgeS005G034082F02LogH5 q11EdgeS005G034082F02LogH4 q11EdgeS005G034082F02LogH5_exact hBridge32
theorem q11EdgeS005G034082F02LogH3_exact : hsum (q11EdgeS005G034082F02LogY ^ 2) 3 3 = q11EdgeS005G034082F02LogH3 := by
  have hBridge1 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge8 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F02LogH3 = N3.frac (119924011764479949810093517841814559744646750832925) (823462521376557197412979654206714815862950645578383) := by simp only [q11EdgeS005G034082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F02LogH4 = N3.frac (3687830040918734757664732) (32538247148304485274025089) := by simp only [q11EdgeS005G034082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32538247148304485274025089 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (117637503053793885344711379172387830837564377939769 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88573523698832135734969 : Int) * (3687830040918734757664732 : Int) * (117637503053793885344711379172387830837564377939769 : Int) = (326644101526580637911734095632389843868910413308 : Int) * 3615360794256053919336121 * 32538247148304485274025089 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH4) = N3.frac (326644101526580637911734095632389843868910413308) (117637503053793885344711379172387830837564377939769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (117637503053793885344711379172387830837564377939769 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (823462521376557197412979654206714815862950645578383 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 117637503053793885344711379172387830837564377939769 + (326644101526580637911734095632389843868910413308 : Int) * 7) * (823462521376557197412979654206714815862950645578383 : Int) = (119924011764479949810093517841814559744646750832925 : Int) * 7 * 117637503053793885344711379172387830837564377939769 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH4)) = N3.frac (119924011764479949810093517841814559744646750832925) (823462521376557197412979654206714815862950645578383) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (823462521376557197412979654206714815862950645578383 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (823462521376557197412979654206714815862950645578383 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (119924011764479949810093517841814559744646750832925 : Int) * 823462521376557197412979654206714815862950645578383 = (119924011764479949810093517841814559744646750832925 : Int) * 823462521376557197412979654206714815862950645578383 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH4)) = q11EdgeS005G034082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F02LogY ^ 2) 3 2 q11EdgeS005G034082F02LogH4 q11EdgeS005G034082F02LogH3 q11EdgeS005G034082F02LogH4_exact hBridge32
theorem q11EdgeS005G034082F02LogH2_exact : hsum (q11EdgeS005G034082F02LogY ^ 2) 2 4 = q11EdgeS005G034082F02LogH2 := by
  have hBridge1 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge8 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F02LogH2 = N3.frac (3030224576814443551674377836450100971109922474684224924998319242064423943968) (14885570576620213041251383299057469002441916701248812112213489113877143361715) := by simp only [q11EdgeS005G034082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F02LogH3 = N3.frac (119924011764479949810093517841814559744646750832925) (823462521376557197412979654206714815862950645578383) := by simp only [q11EdgeS005G034082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (823462521376557197412979654206714815862950645578383 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2977114115324042608250276659811493800488383340249762422442697822775428672343 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88573523698832135734969 : Int) * (119924011764479949810093517841814559744646750832925 : Int) * (2977114115324042608250276659811493800488383340249762422442697822775428672343 : Int) = (10622092298080188684820235327721434124307826886892500511124283857799054325 : Int) * 3615360794256053919336121 * 823462521376557197412979654206714815862950645578383 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH3) = N3.frac (10622092298080188684820235327721434124307826886892500511124283857799054325) (2977114115324042608250276659811493800488383340249762422442697822775428672343) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2977114115324042608250276659811493800488383340249762422442697822775428672343 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14885570576620213041251383299057469002441916701248812112213489113877143361715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2977114115324042608250276659811493800488383340249762422442697822775428672343 + (10622092298080188684820235327721434124307826886892500511124283857799054325 : Int) * 5) * (14885570576620213041251383299057469002441916701248812112213489113877143361715 : Int) = (3030224576814443551674377836450100971109922474684224924998319242064423943968 : Int) * 5 * 2977114115324042608250276659811493800488383340249762422442697822775428672343 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH3)) = N3.frac (3030224576814443551674377836450100971109922474684224924998319242064423943968) (14885570576620213041251383299057469002441916701248812112213489113877143361715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14885570576620213041251383299057469002441916701248812112213489113877143361715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14885570576620213041251383299057469002441916701248812112213489113877143361715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3030224576814443551674377836450100971109922474684224924998319242064423943968 : Int) * 14885570576620213041251383299057469002441916701248812112213489113877143361715 = (3030224576814443551674377836450100971109922474684224924998319242064423943968 : Int) * 14885570576620213041251383299057469002441916701248812112213489113877143361715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH3)) = q11EdgeS005G034082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F02LogY ^ 2) 2 3 q11EdgeS005G034082F02LogH3 q11EdgeS005G034082F02LogH2 q11EdgeS005G034082F02LogH3_exact hBridge32
theorem q11EdgeS005G034082F02LogH1_exact : hsum (q11EdgeS005G034082F02LogY ^ 2) 1 5 = q11EdgeS005G034082F02LogH1 := by
  have hBridge1 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge8 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F02LogH1 = N3.frac (18207300422648657677083530429954572497634619758546386493890283243876185928228407119408945285010219497) (53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515) := by simp only [q11EdgeS005G034082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F02LogH2 = N3.frac (3030224576814443551674377836450100971109922474684224924998319242064423943968) (14885570576620213041251383299057469002441916701248812112213489113877143361715) := by simp only [q11EdgeS005G034082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14885570576620213041251383299057469002441916701248812112213489113877143361715 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88573523698832135734969 : Int) * (3030224576814443551674377836450100971109922474684224924998319242064423943968 : Int) * (53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515 : Int) = (268397668367257695428262406857826307690597740523874817435260870801316237927353246593125413354216992 : Int) * 3615360794256053919336121 * 14885570576620213041251383299057469002441916701248812112213489113877143361715 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH2) = N3.frac (268397668367257695428262406857826307690597740523874817435260870801316237927353246593125413354216992) (53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515 + (268397668367257695428262406857826307690597740523874817435260870801316237927353246593125413354216992 : Int) * 3) * (53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515 : Int) = (18207300422648657677083530429954572497634619758546386493890283243876185928228407119408945285010219497 : Int) * 3 * 53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH2)) = N3.frac (18207300422648657677083530429954572497634619758546386493890283243876185928228407119408945285010219497) (53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18207300422648657677083530429954572497634619758546386493890283243876185928228407119408945285010219497 : Int) * 53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515 = (18207300422648657677083530429954572497634619758546386493890283243876185928228407119408945285010219497 : Int) * 53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH2)) = q11EdgeS005G034082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F02LogY ^ 2) 1 4 q11EdgeS005G034082F02LogH2 q11EdgeS005G034082F02LogH1 q11EdgeS005G034082F02LogH2_exact hBridge32
theorem q11EdgeS005G034082F02LogH0_exact : hsum (q11EdgeS005G034082F02LogY ^ 2) 0 6 = q11EdgeS005G034082F02LogH0 := by
  have hBridge1 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge8 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F02LogH0 = N3.frac (196179501884879973729804240822293988358952681506605839117205139466878686967667757245602713840266017806008661093165675047439908) (194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315) := by simp only [q11EdgeS005G034082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F02LogH1 = N3.frac (18207300422648657677083530429954572497634619758546386493890283243876185928228407119408945285010219497) (53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515) := by simp only [q11EdgeS005G034082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88573523698832135734969 : Int) * (18207300422648657677083530429954572497634619758546386493890283243876185928228407119408945285010219497 : Int) * (194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315 : Int) = (1612684755477227242008049839152866644045434566887428780475654981757572193566983440593582971997451555619326226085812108490593 : Int) * 3615360794256053919336121 * 53816708262844199944965804069290238569832066054067535029365067119224609070903161618447459614968007515 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH1) = N3.frac (1612684755477227242008049839152866644045434566887428780475654981757572193566983440593582971997451555619326226085812108490593) (194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315 + (1612684755477227242008049839152866644045434566887428780475654981757572193566983440593582971997451555619326226085812108490593 : Int) * 1) * (194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315 : Int) = (196179501884879973729804240822293988358952681506605839117205139466878686967667757245602713840266017806008661093165675047439908 : Int) * 1 * 194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH1)) = N3.frac (196179501884879973729804240822293988358952681506605839117205139466878686967667757245602713840266017806008661093165675047439908) (194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (196179501884879973729804240822293988358952681506605839117205139466878686967667757245602713840266017806008661093165675047439908 : Int) * 194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315 = (196179501884879973729804240822293988358952681506605839117205139466878686967667757245602713840266017806008661093165675047439908 : Int) * 194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082F02LogY ^ 2) * q11EdgeS005G034082F02LogH1)) = q11EdgeS005G034082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F02LogY ^ 2) 0 5 q11EdgeS005G034082F02LogH1 q11EdgeS005G034082F02LogH0 q11EdgeS005G034082F02LogH1_exact hBridge32
theorem q11EdgeS005G034082F02LogP0_exact : (q11EdgeS005G034082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082F02LogP0 := by
  have hBridge1 : q11EdgeS005G034082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082F02LogP1_exact : (q11EdgeS005G034082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082F02LogP1 := by
  have hBridge1 : q11EdgeS005G034082F02LogP1 = N3.frac (88573523698832135734969) (3615360794256053919336121) := by simp only [q11EdgeS005G034082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge10 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (88573523698832135734969 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1 * 3615360794256053919336121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F02LogP0 * (q11EdgeS005G034082F02LogY ^ 2)) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (88573523698832135734969 : Int) * 3615360794256053919336121 = (88573523698832135734969 : Int) * 3615360794256053919336121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F02LogP0 * (q11EdgeS005G034082F02LogY ^ 2)) = q11EdgeS005G034082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F02LogY ^ 2) 0 q11EdgeS005G034082F02LogP0 q11EdgeS005G034082F02LogP1 q11EdgeS005G034082F02LogP0_exact hBridge19
theorem q11EdgeS005G034082F02LogP2_exact : (q11EdgeS005G034082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082F02LogP2 := by
  have hBridge1 : q11EdgeS005G034082F02LogP2 = N3.frac (7845269100427577983687151187472136397809430961) (13070833672643765038301264352487536759729375326641) := by simp only [q11EdgeS005G034082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F02LogP1 = N3.frac (88573523698832135734969) (3615360794256053919336121) := by simp only [q11EdgeS005G034082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge10 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge9.trans hBridge8
  have hInt11 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13070833672643765038301264352487536759729375326641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (88573523698832135734969 : Int) * (88573523698832135734969 : Int) * (13070833672643765038301264352487536759729375326641 : Int) = (7845269100427577983687151187472136397809430961 : Int) * 3615360794256053919336121 * 3615360794256053919336121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F02LogP1 * (q11EdgeS005G034082F02LogY ^ 2)) = N3.frac (7845269100427577983687151187472136397809430961) (13070833672643765038301264352487536759729375326641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13070833672643765038301264352487536759729375326641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13070833672643765038301264352487536759729375326641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7845269100427577983687151187472136397809430961 : Int) * 13070833672643765038301264352487536759729375326641 = (7845269100427577983687151187472136397809430961 : Int) * 13070833672643765038301264352487536759729375326641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F02LogP1 * (q11EdgeS005G034082F02LogY ^ 2)) = q11EdgeS005G034082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F02LogY ^ 2) 1 q11EdgeS005G034082F02LogP1 q11EdgeS005G034082F02LogP2 q11EdgeS005G034082F02LogP1_exact hBridge19
theorem q11EdgeS005G034082F02LogP3_exact : (q11EdgeS005G034082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082F02LogP3 := by
  have hBridge1 : q11EdgeS005G034082F02LogP3 = N3.frac (694883128590437549239770831199284184592010935838628180772331398975209) (47255779608318136638893280314468155563307672067456546387979330520244899561) := by simp only [q11EdgeS005G034082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F02LogP2 = N3.frac (7845269100427577983687151187472136397809430961) (13070833672643765038301264352487536759729375326641) := by simp only [q11EdgeS005G034082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge10 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge9.trans hBridge8
  have hInt11 : (13070833672643765038301264352487536759729375326641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47255779608318136638893280314468155563307672067456546387979330520244899561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7845269100427577983687151187472136397809430961 : Int) * (88573523698832135734969 : Int) * (47255779608318136638893280314468155563307672067456546387979330520244899561 : Int) = (694883128590437549239770831199284184592010935838628180772331398975209 : Int) * 13070833672643765038301264352487536759729375326641 * 3615360794256053919336121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F02LogP2 * (q11EdgeS005G034082F02LogY ^ 2)) = N3.frac (694883128590437549239770831199284184592010935838628180772331398975209) (47255779608318136638893280314468155563307672067456546387979330520244899561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47255779608318136638893280314468155563307672067456546387979330520244899561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (47255779608318136638893280314468155563307672067456546387979330520244899561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (694883128590437549239770831199284184592010935838628180772331398975209 : Int) * 47255779608318136638893280314468155563307672067456546387979330520244899561 = (694883128590437549239770831199284184592010935838628180772331398975209 : Int) * 47255779608318136638893280314468155563307672067456546387979330520244899561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F02LogP2 * (q11EdgeS005G034082F02LogY ^ 2)) = q11EdgeS005G034082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F02LogY ^ 2) 2 q11EdgeS005G034082F02LogP2 q11EdgeS005G034082F02LogP3 q11EdgeS005G034082F02LogP2_exact hBridge19
theorem q11EdgeS005G034082F02LogP4_exact : (q11EdgeS005G034082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082F02LogP4 := by
  have hBridge1 : q11EdgeS005G034082F02LogP4 = N3.frac (61548247258123738686705045488340887312422231467630061558948485473427866658748753514625383521) (170846692897918095063383504981873773237562114457357254061476403553093997050486227360150665444342881) := by simp only [q11EdgeS005G034082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F02LogP3 = N3.frac (694883128590437549239770831199284184592010935838628180772331398975209) (47255779608318136638893280314468155563307672067456546387979330520244899561) := by simp only [q11EdgeS005G034082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge10 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge9.trans hBridge8
  have hInt11 : (47255779608318136638893280314468155563307672067456546387979330520244899561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (170846692897918095063383504981873773237562114457357254061476403553093997050486227360150665444342881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (694883128590437549239770831199284184592010935838628180772331398975209 : Int) * (88573523698832135734969 : Int) * (170846692897918095063383504981873773237562114457357254061476403553093997050486227360150665444342881 : Int) = (61548247258123738686705045488340887312422231467630061558948485473427866658748753514625383521 : Int) * 47255779608318136638893280314468155563307672067456546387979330520244899561 * 3615360794256053919336121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F02LogP3 * (q11EdgeS005G034082F02LogY ^ 2)) = N3.frac (61548247258123738686705045488340887312422231467630061558948485473427866658748753514625383521) (170846692897918095063383504981873773237562114457357254061476403553093997050486227360150665444342881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (170846692897918095063383504981873773237562114457357254061476403553093997050486227360150665444342881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (170846692897918095063383504981873773237562114457357254061476403553093997050486227360150665444342881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61548247258123738686705045488340887312422231467630061558948485473427866658748753514625383521 : Int) * 170846692897918095063383504981873773237562114457357254061476403553093997050486227360150665444342881 = (61548247258123738686705045488340887312422231467630061558948485473427866658748753514625383521 : Int) * 170846692897918095063383504981873773237562114457357254061476403553093997050486227360150665444342881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F02LogP3 * (q11EdgeS005G034082F02LogY ^ 2)) = q11EdgeS005G034082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F02LogY ^ 2) 3 q11EdgeS005G034082F02LogP3 q11EdgeS005G034082F02LogP4 q11EdgeS005G034082F02LogP3_exact hBridge19
theorem q11EdgeS005G034082F02LogP5_exact : (q11EdgeS005G034082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082F02LogP5 := by
  have hBridge1 : q11EdgeS005G034082F02LogP5 = N3.frac (5451545137139002987551421280445736966925539170464308658094693882849826208670507116197515821209437596064950836045849) (617672435331437290437448225343305148301292847427677493132474553921019411981272297793679780534185924604410586879618612504601) := by simp only [q11EdgeS005G034082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F02LogP4 = N3.frac (61548247258123738686705045488340887312422231467630061558948485473427866658748753514625383521) (170846692897918095063383504981873773237562114457357254061476403553093997050486227360150665444342881) := by simp only [q11EdgeS005G034082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge10 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge9.trans hBridge8
  have hInt11 : (170846692897918095063383504981873773237562114457357254061476403553093997050486227360150665444342881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (617672435331437290437448225343305148301292847427677493132474553921019411981272297793679780534185924604410586879618612504601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61548247258123738686705045488340887312422231467630061558948485473427866658748753514625383521 : Int) * (88573523698832135734969 : Int) * (617672435331437290437448225343305148301292847427677493132474553921019411981272297793679780534185924604410586879618612504601 : Int) = (5451545137139002987551421280445736966925539170464308658094693882849826208670507116197515821209437596064950836045849 : Int) * 170846692897918095063383504981873773237562114457357254061476403553093997050486227360150665444342881 * 3615360794256053919336121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F02LogP4 * (q11EdgeS005G034082F02LogY ^ 2)) = N3.frac (5451545137139002987551421280445736966925539170464308658094693882849826208670507116197515821209437596064950836045849) (617672435331437290437448225343305148301292847427677493132474553921019411981272297793679780534185924604410586879618612504601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (617672435331437290437448225343305148301292847427677493132474553921019411981272297793679780534185924604410586879618612504601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (617672435331437290437448225343305148301292847427677493132474553921019411981272297793679780534185924604410586879618612504601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5451545137139002987551421280445736966925539170464308658094693882849826208670507116197515821209437596064950836045849 : Int) * 617672435331437290437448225343305148301292847427677493132474553921019411981272297793679780534185924604410586879618612504601 = (5451545137139002987551421280445736966925539170464308658094693882849826208670507116197515821209437596064950836045849 : Int) * 617672435331437290437448225343305148301292847427677493132474553921019411981272297793679780534185924604410586879618612504601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F02LogP4 * (q11EdgeS005G034082F02LogY ^ 2)) = q11EdgeS005G034082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F02LogY ^ 2) 4 q11EdgeS005G034082F02LogP4 q11EdgeS005G034082F02LogP5 q11EdgeS005G034082F02LogP4_exact hBridge19
theorem q11EdgeS005G034082F02LogP6_exact : (q11EdgeS005G034082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082F02LogP6 := by
  have hBridge1 : q11EdgeS005G034082F02LogP6 = N3.frac (482862562399634566557388453926103975947938146315443140972847864222840815694262963646604258438115016448765195376192567422243465575396593681) (2233108706389936223449642682066350499504723798688688255250057494803596636958460044132929871764584155764973656265632891941388017842903779234977992721) := by simp only [q11EdgeS005G034082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F02LogP5 = N3.frac (5451545137139002987551421280445736966925539170464308658094693882849826208670507116197515821209437596064950836045849) (617672435331437290437448225343305148301292847427677493132474553921019411981272297793679780534185924604410586879618612504601) := by simp only [q11EdgeS005G034082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge10 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge9.trans hBridge8
  have hInt11 : (617672435331437290437448225343305148301292847427677493132474553921019411981272297793679780534185924604410586879618612504601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2233108706389936223449642682066350499504723798688688255250057494803596636958460044132929871764584155764973656265632891941388017842903779234977992721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5451545137139002987551421280445736966925539170464308658094693882849826208670507116197515821209437596064950836045849 : Int) * (88573523698832135734969 : Int) * (2233108706389936223449642682066350499504723798688688255250057494803596636958460044132929871764584155764973656265632891941388017842903779234977992721 : Int) = (482862562399634566557388453926103975947938146315443140972847864222840815694262963646604258438115016448765195376192567422243465575396593681 : Int) * 617672435331437290437448225343305148301292847427677493132474553921019411981272297793679780534185924604410586879618612504601 * 3615360794256053919336121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F02LogP5 * (q11EdgeS005G034082F02LogY ^ 2)) = N3.frac (482862562399634566557388453926103975947938146315443140972847864222840815694262963646604258438115016448765195376192567422243465575396593681) (2233108706389936223449642682066350499504723798688688255250057494803596636958460044132929871764584155764973656265632891941388017842903779234977992721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2233108706389936223449642682066350499504723798688688255250057494803596636958460044132929871764584155764973656265632891941388017842903779234977992721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2233108706389936223449642682066350499504723798688688255250057494803596636958460044132929871764584155764973656265632891941388017842903779234977992721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (482862562399634566557388453926103975947938146315443140972847864222840815694262963646604258438115016448765195376192567422243465575396593681 : Int) * 2233108706389936223449642682066350499504723798688688255250057494803596636958460044132929871764584155764973656265632891941388017842903779234977992721 = (482862562399634566557388453926103975947938146315443140972847864222840815694262963646604258438115016448765195376192567422243465575396593681 : Int) * 2233108706389936223449642682066350499504723798688688255250057494803596636958460044132929871764584155764973656265632891941388017842903779234977992721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F02LogP5 * (q11EdgeS005G034082F02LogY ^ 2)) = q11EdgeS005G034082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F02LogY ^ 2) 5 q11EdgeS005G034082F02LogP5 q11EdgeS005G034082F02LogP6 q11EdgeS005G034082F02LogP5_exact hBridge19
def q11EdgeS005G034082F02LogPositive : QI := ⟨((1939321140625 : Rat) / 1099511627776), ((484830285195 : Rat) / 274877906944)⟩
theorem q11EdgeS005G034082F02LogPositive_exact : logPos q11EdgeS005G034082F02LogArgument q11EdgeS005G034082F02LogK = q11EdgeS005G034082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082F02LogArgument q11EdgeS005G034082F02LogK q11EdgeS005G034082F02LogDown q11EdgeS005G034082F02LogUp q11EdgeS005G034082F02LogY q11EdgeS005G034082F02LogH0 q11EdgeS005G034082F02LogP6 q11EdgeS005G034082F02LogPositive
    q11EdgeS005G034082F02LogDown_exact q11EdgeS005G034082F02LogUp_exact q11EdgeS005G034082F02LogY_exact q11EdgeS005G034082F02LogH0_exact q11EdgeS005G034082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F02LogDown = N3.frac (801898584213) (1099511627776) := by simp only [q11EdgeS005G034082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082F02LogUp = N3.frac (400949292107) (549755813888) := by simp only [q11EdgeS005G034082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082F02LogY = N3.frac (-297613043563) (1901410211989) := by simp only [q11EdgeS005G034082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082F02LogH0 = N3.frac (196179501884879973729804240822293988358952681506605839117205139466878686967667757245602713840266017806008661093165675047439908) (194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315) := by simp only [q11EdgeS005G034082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082F02LogP6 = N3.frac (482862562399634566557388453926103975947938146315443140972847864222840815694262963646604258438115016448765195376192567422243465575396593681) (2233108706389936223449642682066350499504723798688688255250057494803596636958460044132929871764584155764973656265632891941388017842903779234977992721) := by simp only [q11EdgeS005G034082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (801898584213 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1901410211989 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-297613043563 : Int) * 1 < (0 : Int) * 1901410211989 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G034082F02LogY) = N3.frac (297613043563) (1901410211989) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-297613043563) (1901410211989))
  have hInt18 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-297613043563 : Int) * (196179501884879973729804240822293988358952681506605839117205139466878686967667757245602713840266017806008661093165675047439908 : Int) * (369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535 : Int) = (-58385578640632424232674525115307523699065999282281148069458942634963657260144744609646069364334113380808189337075619249470035431228712204 : Int) * 1901410211989 * 194566817129402746487796190983141121714907246939718410336729484485121114774100773805009130868268566250389334867079862938949315 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogH0) = N3.frac (-58385578640632424232674525115307523699065999282281148069458942634963657260144744609646069364334113380808189337075619249470035431228712204) (369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-58385578640632424232674525115307523699065999282281148069458942634963657260144744609646069364334113380808189337075619249470035431228712204 : Int) * (369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535 : Int) = (-116771157281264848465349050230615047398131998564562296138917885269927314520289489219292138728668226761616378674151238498940070862457424408 : Int) * 1 * 369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogH0)) = N3.frac (-116771157281264848465349050230615047398131998564562296138917885269927314520289489219292138728668226761616378674151238498940070862457424408) (369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2233108706389936223449642682066350499504723798688688255250057494803596636958460044132929871764584155764973656265632891941388017842903779234977992721 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4246055698811370193525575164974082031826852917571552095631346363398944947398832984701780483167568545115509156221037455161525720769580189374508761383386308932069 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (297613043563 : Int) * (482862562399634566557388453926103975947938146315443140972847864222840815694262963646604258438115016448765195376192567422243465575396593681 : Int) * (4246055698811370193525575164974082031826852917571552095631346363398944947398832984701780483167568545115509156221037455161525720769580189374508761383386308932069 : Int) = (143706196818384248072124672877822800976661219759407447454001721615123832820831137488934318503564034729970817649053004741312959135482597296185263525403 : Int) * 1901410211989 * 2233108706389936223449642682066350499504723798688688255250057494803596636958460044132929871764584155764973656265632891941388017842903779234977992721 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G034082F02LogY) * q11EdgeS005G034082F02LogP6) = N3.frac (143706196818384248072124672877822800976661219759407447454001721615123832820831137488934318503564034729970817649053004741312959135482597296185263525403) (4246055698811370193525575164974082031826852917571552095631346363398944947398832984701780483167568545115509156221037455161525720769580189374508761383386308932069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1901410211989 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-297613043563 : Int) * (-297613043563 : Int) * (3615360794256053919336121 : Int) = (88573523698832135734969 : Int) * 1901410211989 * 1901410211989 := by decide +kernel
  have hBridge37 : (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) = N3.frac (88573523698832135734969) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G034082F02LogY ^ 2) = (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogY) := pow_two q11EdgeS005G034082F02LogY
  have hBridge39 : (q11EdgeS005G034082F02LogY ^ 2) = N3.frac (88573523698832135734969) (3615360794256053919336121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3615360794256053919336121 - (88573523698832135734969 : Int) * 1) * (3615360794256053919336121 : Int) = (3526787270557221783601152 : Int) * 1 * 3615360794256053919336121 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G034082F02LogY ^ 2)) = N3.frac (3526787270557221783601152) (3615360794256053919336121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4246055698811370193525575164974082031826852917571552095631346363398944947398832984701780483167568545115509156221037455161525720769580189374508761383386308932069 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3615360794256053919336121 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4142030641156614279494918151299655259918637143191553968416168465200655024505659657042057605187823886401791484305618724750135705336982648041613379139715756720128 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3526787270557221783601152 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (143706196818384248072124672877822800976661219759407447454001721615123832820831137488934318503564034729970817649053004741312959135482597296185263525403 : Int) * 3615360794256053919336121 * (4142030641156614279494918151299655259918637143191553968416168465200655024505659657042057605187823886401791484305618724750135705336982648041613379139715756720128 : Int) = (143706196818384248072124672877822800976661219759407447454001721615123832820831137488934318503564034729970817649053004741312959135482597296185263525403 : Int) * 4246055698811370193525575164974082031826852917571552095631346363398944947398832984701780483167568545115509156221037455161525720769580189374508761383386308932069 * (3526787270557221783601152 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G034082F02LogY) * q11EdgeS005G034082F02LogP6) / ((1 : Rat) - (q11EdgeS005G034082F02LogY ^ 2))) = N3.frac (143706196818384248072124672877822800976661219759407447454001721615123832820831137488934318503564034729970817649053004741312959135482597296185263525403) (4142030641156614279494918151299655259918637143191553968416168465200655024505659657042057605187823886401791484305618724750135705336982648041613379139715756720128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4142030641156614279494918151299655259918637143191553968416168465200655024505659657042057605187823886401791484305618724750135705336982648041613379139715756720128 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2071015320578307139747459075649827629959318571595776984208084232600327512252829828521028802593911943200895742152809362375067852668491324020806689569857878360064 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (143706196818384248072124672877822800976661219759407447454001721615123832820831137488934318503564034729970817649053004741312959135482597296185263525403 : Int) * (2071015320578307139747459075649827629959318571595776984208084232600327512252829828521028802593911943200895742152809362375067852668491324020806689569857878360064 : Int) = (143706196818384248072124672877822800976661219759407447454001721615123832820831137488934318503564034729970817649053004741312959135482597296185263525403 : Int) * 1 * 4142030641156614279494918151299655259918637143191553968416168465200655024505659657042057605187823886401791484305618724750135705336982648041613379139715756720128 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G034082F02LogY) * q11EdgeS005G034082F02LogP6) / ((1 : Rat) - (q11EdgeS005G034082F02LogY ^ 2)))) = N3.frac (143706196818384248072124672877822800976661219759407447454001721615123832820831137488934318503564034729970817649053004741312959135482597296185263525403) (2071015320578307139747459075649827629959318571595776984208084232600327512252829828521028802593911943200895742152809362375067852668491324020806689569857878360064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G034082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G034082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G034082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G034082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((400949292107 : Int) * 1099511627776 - (801898584213 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G034082F02LogUp - q11EdgeS005G034082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (801898584213 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (801898584213 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (801898584213 : Int) = (1 : Int) * 1099511627776 * (801898584213 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082F02LogUp - q11EdgeS005G034082F02LogDown) / q11EdgeS005G034082F02LogDown) = N3.frac (1) (801898584213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2071015320578307139747459075649827629959318571595776984208084232600327512252829828521028802593911943200895742152809362375067852668491324020806689569857878360064 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-116771157281264848465349050230615047398131998564562296138917885269927314520289489219292138728668226761616378674151238498940070862457424408 : Int) * 2071015320578307139747459075649827629959318571595776984208084232600327512252829828521028802593911943200895742152809362375067852668491324020806689569857878360064 - (143706196818384248072124672877822800976661219759407447454001721615123832820831137488934318503564034729970817649053004741312959135482597296185263525403 : Int) * 369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535) * (217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720 : Int) = (-68637838526389168932515198140732632503118051512417411279352188618584474077028706835618368955800669569502513520658372908785346966400154132785902954319700180453651 : Int) * 369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535 * 2071015320578307139747459075649827629959318571595776984208084232600327512252829828521028802593911943200895742152809362375067852668491324020806689569857878360064 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082F02LogY) * q11EdgeS005G034082F02LogP6) / ((1 : Rat) - (q11EdgeS005G034082F02LogY ^ 2))))) = N3.frac (-68637838526389168932515198140732632503118051512417411279352188618584474077028706835618368955800669569502513520658372908785346966400154132785902954319700180453651) (217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G034082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (20738278261253571479175873083422842135022015573268564542946705286315382841734612655134966304050517467126279156307695679605686619776877310007543793185718272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-68637838526389168932515198140732632503118051512417411279352188618584474077028706835618368955800669569502513520658372908785346966400154132785902954319700180453651 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720) * (20738278261253571479175873083422842135022015573268564542946705286315382841734612655134966304050517467126279156307695679605686619776877310007543793185718272000000000000000000000 : Int) = (36578222945740877867190934825517528769405732816027994030092424326004148868572926484621466051384614125457142408378835764699860655791626164506322288397464490161324463337590530397 : Int) * 217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082F02LogY) * q11EdgeS005G034082F02LogP6) / ((1 : Rat) - (q11EdgeS005G034082F02LogY ^ 2))))) + ((q11EdgeS005G034082F02LogK : Rat) * L2.lo)) = N3.frac (36578222945740877867190934825517528769405732816027994030092424326004148868572926484621466051384614125457142408378835764699860655791626164506322288397464490161324463337590530397) (20738278261253571479175873083422842135022015573268564542946705286315382841734612655134966304050517467126279156307695679605686619776877310007543793185718272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2071015320578307139747459075649827629959318571595776984208084232600327512252829828521028802593911943200895742152809362375067852668491324020806689569857878360064 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-116771157281264848465349050230615047398131998564562296138917885269927314520289489219292138728668226761616378674151238498940070862457424408 : Int) * 2071015320578307139747459075649827629959318571595776984208084232600327512252829828521028802593911943200895742152809362375067852668491324020806689569857878360064 + (143706196818384248072124672877822800976661219759407447454001721615123832820831137488934318503564034729970817649053004741312959135482597296185263525403 : Int) * 369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535) * (217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720 : Int) = (-68637838496210867600654506045586451198775263307318555129876624653244112537852701943243830083124462683754066227364501202484215970724432714334557522120794840119021 : Int) * 369951333004042672644319380698681090565045039625122354102326897967800825358962952167431349674315178187537876063399031328140681599076337535 * 2071015320578307139747459075649827629959318571595776984208084232600327512252829828521028802593911943200895742152809362375067852668491324020806689569857878360064 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082F02LogY) * q11EdgeS005G034082F02LogP6) / ((1 : Rat) - (q11EdgeS005G034082F02LogY ^ 2))))) = N3.frac (-68637838496210867600654506045586451198775263307318555129876624653244112537852701943243830083124462683754066227364501202484215970724432714334557522120794840119021) (217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (801898584213 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-68637838496210867600654506045586451198775263307318555129876624653244112537852701943243830083124462683754066227364501202484215970724432714334557522120794840119021 : Int) * 801898584213 + (1 : Int) * 217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720) * (217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720 : Int) = (-68637838495939690405755055384927970459740842585942899431793309519655969525283471708626903646425202103371973608013139029478801560117082327654206485786666668537581 : Int) * 217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720 * 801898584213 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082F02LogY) * q11EdgeS005G034082F02LogP6) / ((1 : Rat) - (q11EdgeS005G034082F02LogY ^ 2))))) + ((q11EdgeS005G034082F02LogUp - q11EdgeS005G034082F02LogDown) / q11EdgeS005G034082F02LogDown)) = N3.frac (-68637838495939690405755055384927970459740842585942899431793309519655969525283471708626903646425202103371973608013139029478801560117082327654206485786666668537581) (217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G034082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (20738278261253571479175873083422842135022015573268564542946705286315382841734612655134966304050517467126279156307695679605686619776877310007543793185718272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-68637838495939690405755055384927970459740842585942899431793309519655969525283471708626903646425202103371973608013139029478801560117082327654206485786666668537581 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720) * (20738278261253571479175873083422842135022015573268564542946705286315382841734612655134966304050517467126279156307695679605686619776877310007543793185718272000000000000000000000 : Int) = (36578222948644766429146626409321356893680717036084929106900978445970767816724589469494338258619483973910155254892804818103221744073372719289174732295055916913665171804550028963 : Int) * 217456608660722249673483202943231901145728450017556583341848844423034388786547131994708024272360754036094052926044983049382124530191589022184702404835077227806720 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082F02LogY) * q11EdgeS005G034082F02LogP6) / ((1 : Rat) - (q11EdgeS005G034082F02LogY ^ 2))))) + ((q11EdgeS005G034082F02LogUp - q11EdgeS005G034082F02LogDown) / q11EdgeS005G034082F02LogDown)) + ((q11EdgeS005G034082F02LogK : Rat) * L2.hi)) = N3.frac (36578222948644766429146626409321356893680717036084929106900978445970767816724589469494338258619483973910155254892804818103221744073372719289174732295055916913665171804550028963) (20738278261253571479175873083422842135022015573268564542946705286315382841734612655134966304050517467126279156307695679605686619776877310007543793185718272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20738278261253571479175873083422842135022015573268564542946705286315382841734612655134966304050517467126279156307695679605686619776877310007543793185718272000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1939321140625 : Int) * 20738278261253571479175873083422842135022015573268564542946705286315382841734612655134966304050517467126279156307695679605686619776877310007543793185718272000000000000000000000 ≤ (36578222945740877867190934825517528769405732816027994030092424326004148868572926484621466051384614125457142408378835764699860655791626164506322288397464490161324463337590530397 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (36578222945740877867190934825517528769405732816027994030092424326004148868572926484621466051384614125457142408378835764699860655791626164506322288397464490161324463337590530397 : Int) * 1099511627776 < ((1939321140625 : Int)+1) * 20738278261253571479175873083422842135022015573268564542946705286315382841734612655134966304050517467126279156307695679605686619776877310007543793185718272000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082F02LogY) * q11EdgeS005G034082F02LogP6) / ((1 : Rat) - (q11EdgeS005G034082F02LogY ^ 2))))) + ((q11EdgeS005G034082F02LogK : Rat) * L2.lo))) = N3.frac (1939321140625) 1099511627776 := root129_rdn_cert (1939321140625 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20738278261253571479175873083422842135022015573268564542946705286315382841734612655134966304050517467126279156307695679605686619776877310007543793185718272000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1939321140780 : Int)-1) * 20738278261253571479175873083422842135022015573268564542946705286315382841734612655134966304050517467126279156307695679605686619776877310007543793185718272000000000000000000000 < (36578222948644766429146626409321356893680717036084929106900978445970767816724589469494338258619483973910155254892804818103221744073372719289174732295055916913665171804550028963 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (36578222948644766429146626409321356893680717036084929106900978445970767816724589469494338258619483973910155254892804818103221744073372719289174732295055916913665171804550028963 : Int) * 1099511627776 ≤ (1939321140780 : Int) * 20738278261253571479175873083422842135022015573268564542946705286315382841734612655134966304050517467126279156307695679605686619776877310007543793185718272000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082F02LogY) * q11EdgeS005G034082F02LogP6) / ((1 : Rat) - (q11EdgeS005G034082F02LogY ^ 2))))) + ((q11EdgeS005G034082F02LogUp - q11EdgeS005G034082F02LogDown) / q11EdgeS005G034082F02LogDown)) + ((q11EdgeS005G034082F02LogK : Rat) * L2.hi))) = N3.frac (1939321140780) 1099511627776 := root129_rup_cert (1939321140780 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G034082F02LogPositive.lo = N3.frac (1939321140625) (1099511627776) := by simp only [q11EdgeS005G034082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G034082F02LogPositive.hi = N3.frac (484830285195) (274877906944) := by simp only [q11EdgeS005G034082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1939321140625 : Int) * 1099511627776 = (1939321140625 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082F02LogY) * q11EdgeS005G034082F02LogP6) / ((1 : Rat) - (q11EdgeS005G034082F02LogY ^ 2))))) + ((q11EdgeS005G034082F02LogK : Rat) * L2.lo))) = q11EdgeS005G034082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1939321140780 : Int) * 274877906944 = (484830285195 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G034082F02LogY * q11EdgeS005G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082F02LogY) * q11EdgeS005G034082F02LogP6) / ((1 : Rat) - (q11EdgeS005G034082F02LogY ^ 2))))) + ((q11EdgeS005G034082F02LogUp - q11EdgeS005G034082F02LogDown) / q11EdgeS005G034082F02LogDown)) + ((q11EdgeS005G034082F02LogK : Rat) * L2.hi))) = q11EdgeS005G034082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G034082F02LogValue : QI := ⟨((1939321140625 : Rat) / 1099511627776), ((484830285195 : Rat) / 274877906944)⟩
theorem q11EdgeS005G034082F02LogValue_exact : logI q11EdgeS005G034082F02LogArgument = q11EdgeS005G034082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082F02LogArgument q11EdgeS005G034082F02LogK q11EdgeS005G034082F02LogPositive q11EdgeS005G034082F02LogValue q11EdgeS005G034082F02LogK_exact q11EdgeS005G034082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F02LogArgument = N3.frac (444650079588759495291904750906267934578355583161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 76209439451589562229298702971681882604025000000 < (444650079588759495291904750906267934578355583161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082F02LogPositive.lo = N3.frac (1939321140625) (1099511627776) := by simp only [q11EdgeS005G034082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082F02LogPositive.hi = N3.frac (484830285195) (274877906944) := by simp only [q11EdgeS005G034082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082F02LogValue.lo = N3.frac (1939321140625) (1099511627776) := by simp only [q11EdgeS005G034082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082F02LogValue.hi = N3.frac (484830285195) (274877906944) := by simp only [q11EdgeS005G034082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1939321140625 : Int) * 1099511627776 = (1939321140625 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082F02LogPositive.lo = q11EdgeS005G034082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (484830285195 : Int) * 274877906944 = (484830285195 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082F02LogPositive.hi = q11EdgeS005G034082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082F02AtanMagnitude : Rat := ((661470132249974911806869 : Rat) / 84305063489450000000000)
def q11EdgeS005G034082F02AtanReduced : Rat := ((84305063489450000000000 : Rat) / 661470132249974911806869)
def q11EdgeS005G034082F02AtanRatio : Rat := ((-324249878292174911806869 : Rat) / 2730185592489349647227476)
def q11EdgeS005G034082F02AtanDown : Rat := ((-65291625681 : Rat) / 549755813888)
def q11EdgeS005G034082F02AtanUp : Rat := ((-130583251361 : Rat) / 1099511627776)
def q11EdgeS005G034082F02AtanIndex : Nat := 1
theorem q11EdgeS005G034082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082F02AtanArgument = q11EdgeS005G034082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082F02AtanArgument = N3.frac (661470132249974911806869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 84305063489450000000000 ≤ (661470132249974911806869 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G034082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G034082F02AtanMagnitude = N3.frac (661470132249974911806869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (661470132249974911806869 : Int) * 84305063489450000000000 = (661470132249974911806869 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G034082F02AtanArgument = q11EdgeS005G034082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G034082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082F02AtanMagnitude = q11EdgeS005G034082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G034082F02AtanMagnitude = N3.frac (661470132249974911806869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 84305063489450000000000 < (661470132249974911806869 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (661470132249974911806869 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (661470132249974911806869 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 84305063489450000000000 * (661470132249974911806869 : Int) = (84305063489450000000000 : Int) * 1 * (661470132249974911806869 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082F02AtanMagnitude) = N3.frac (84305063489450000000000) (661470132249974911806869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082F02AtanReduced = N3.frac (84305063489450000000000) (661470132249974911806869) := by simp only [q11EdgeS005G034082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (661470132249974911806869 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (661470132249974911806869 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (84305063489450000000000 : Int) * 661470132249974911806869 = (84305063489450000000000 : Int) * 661470132249974911806869 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082F02AtanMagnitude) = q11EdgeS005G034082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082F02AtanIndex_exact : atIdx q11EdgeS005G034082F02AtanReduced = q11EdgeS005G034082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G034082F02AtanReduced = N3.frac (84305063489450000000000) (661470132249974911806869) := by simp only [q11EdgeS005G034082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (661470132249974911806869 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 661470132249974911806869 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (661470132249974911806869 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (84305063489450000000000 : Int) * 8 < (3 : Int) * 661470132249974911806869 := by decide +kernel
  have hBridge25 : q11EdgeS005G034082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G034082F02AtanIndex]
theorem q11EdgeS005G034082F02AtanRatio_exact : (q11EdgeS005G034082F02AtanReduced - (q11EdgeS005G034082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082F02AtanReduced * ((q11EdgeS005G034082F02AtanIndex : Rat) / 4)) = q11EdgeS005G034082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G034082F02AtanReduced = N3.frac (84305063489450000000000) (661470132249974911806869) := by simp only [q11EdgeS005G034082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G034082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G034082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G034082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (661470132249974911806869 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2645880528999899647227476 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((84305063489450000000000 : Int) * 4 - (1 : Int) * 661470132249974911806869) * (2645880528999899647227476 : Int) = (-324249878292174911806869 : Int) * 661470132249974911806869 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082F02AtanReduced - ((q11EdgeS005G034082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-324249878292174911806869) (2645880528999899647227476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (661470132249974911806869 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (661470132249974911806869 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84305063489450000000000 : Int) * (1 : Int) * (661470132249974911806869 : Int) = (21076265872362500000000 : Int) * 661470132249974911806869 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082F02AtanReduced * ((q11EdgeS005G034082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (21076265872362500000000) (661470132249974911806869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (661470132249974911806869 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (661470132249974911806869 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 661470132249974911806869 + (21076265872362500000000 : Int) * 1) * (661470132249974911806869 : Int) = (682546398122337411806869 : Int) * 1 * 661470132249974911806869 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082F02AtanReduced * ((q11EdgeS005G034082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (682546398122337411806869) (661470132249974911806869) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2645880528999899647227476 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (661470132249974911806869 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2730185592489349647227476 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (682546398122337411806869 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-324249878292174911806869 : Int) * 661470132249974911806869 * (2730185592489349647227476 : Int) = (-324249878292174911806869 : Int) * 2645880528999899647227476 * (682546398122337411806869 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082F02AtanReduced - ((q11EdgeS005G034082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082F02AtanReduced * ((q11EdgeS005G034082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-324249878292174911806869) (2730185592489349647227476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082F02AtanRatio = N3.frac (-324249878292174911806869) (2730185592489349647227476) := by simp only [q11EdgeS005G034082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2730185592489349647227476 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2730185592489349647227476 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-324249878292174911806869 : Int) * 2730185592489349647227476 = (-324249878292174911806869 : Int) * 2730185592489349647227476 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082F02AtanReduced - ((q11EdgeS005G034082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082F02AtanReduced * ((q11EdgeS005G034082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082F02AtanDown_exact : rdn q11EdgeS005G034082F02AtanRatio = q11EdgeS005G034082F02AtanDown := by
  have hBridge1 : q11EdgeS005G034082F02AtanRatio = N3.frac (-324249878292174911806869) (2730185592489349647227476) := by simp only [q11EdgeS005G034082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2730185592489349647227476 : Nat) := by decide +kernel
  have hInt3 : (-130583251362 : Int) * 2730185592489349647227476 ≤ (-324249878292174911806869 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-324249878292174911806869 : Int) * 1099511627776 < ((-130583251362 : Int)+1) * 2730185592489349647227476 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082F02AtanRatio) = N3.frac (-130583251362) 1099511627776 := root129_rdn_cert (-130583251362 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-130583251362 : Int) * 549755813888 = (-65291625681 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082F02AtanRatio) = q11EdgeS005G034082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082F02AtanUp_exact : rup q11EdgeS005G034082F02AtanRatio = q11EdgeS005G034082F02AtanUp := by
  have hBridge1 : q11EdgeS005G034082F02AtanRatio = N3.frac (-324249878292174911806869) (2730185592489349647227476) := by simp only [q11EdgeS005G034082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2730185592489349647227476 : Nat) := by decide +kernel
  have hInt3 : ((-130583251361 : Int)-1) * 2730185592489349647227476 < (-324249878292174911806869 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-324249878292174911806869 : Int) * 1099511627776 ≤ (-130583251361 : Int) * 2730185592489349647227476 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082F02AtanRatio) = N3.frac (-130583251361) 1099511627776 := root129_rup_cert (-130583251361 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082F02AtanUp = N3.frac (-130583251361) (1099511627776) := by simp only [q11EdgeS005G034082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-130583251361 : Int) * 1099511627776 = (-130583251361 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082F02AtanRatio) = q11EdgeS005G034082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082F02AtanH0 : Rat := ((966338970123277959219033508539958510619918222724368864640777525604188955706371865669252639083627938651812890493577325693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G034082F02AtanH1 : Rat := ((3185409145172288131956812722196717709652909780702866666406965132775417335958455272332682480527081 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G034082F02AtanH2 : Rat := ((2104553201806864928640372895949620536342268024020595609702423704143460413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G034082F02AtanH3 : Rat := ((993886510615050869612011545951146989847510024391 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G034082F02AtanH4 : Rat := ((3286179036483619862018135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G034082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082F02AtanP1 : Rat := ((4262996384067818713761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G034082F02AtanP2 : Rat := ((18173138170575297319065947458384196450765121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G034082F02AtanP3 : Rat := ((77472022308327346526632377554205024130919768134982895870541530081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G034082F02AtanP4 : Rat := ((330262950966820864236763044011677120641367225946993454542769968682805352044626310144641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G034082F02AtanP5 : Rat := ((1407909765763124656754557778886448093684691220814473621019682511090769140380255077150660447804053018487104801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G034082F02AtanP6 : Rat := ((6001914240541970041691526895737398499219967863076232766962379369397807782386578359111687057973946370736540069968484585768627866561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G034082F02AtanH6_exact : hsum (-q11EdgeS005G034082F02AtanDown ^ 2) 6 0 = q11EdgeS005G034082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65291625681 : Int) * (-65291625681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02AtanDown ^ 2) = (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) := pow_two q11EdgeS005G034082F02AtanDown
  have hBridge8 : (q11EdgeS005G034082F02AtanDown ^ 2) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F02AtanDown ^ 2)) = N3.frac (-4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082F02AtanH5_exact : hsum (-q11EdgeS005G034082F02AtanDown ^ 2) 5 1 = q11EdgeS005G034082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65291625681 : Int) * (-65291625681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02AtanDown ^ 2) = (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) := pow_two q11EdgeS005G034082F02AtanDown
  have hBridge8 : (q11EdgeS005G034082F02AtanDown ^ 2) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F02AtanDown ^ 2)) = N3.frac (-4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4262996384067818713761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH6)) = q11EdgeS005G034082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F02AtanDown ^ 2) 5 0 q11EdgeS005G034082F02AtanH6 q11EdgeS005G034082F02AtanH5 q11EdgeS005G034082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d0fe994c0918b786 : q11EdgeS005G034082F02AtanH4 = N3.frac (3286179036483619862018135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanH4_exact : hsum (-q11EdgeS005G034082F02AtanDown ^ 2) 4 2 = q11EdgeS005G034082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65291625681 : Int) * (-65291625681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02AtanDown ^ 2) = (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) := pow_two q11EdgeS005G034082F02AtanDown
  have hBridge8 : (q11EdgeS005G034082F02AtanDown ^ 2) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F02AtanDown ^ 2)) = N3.frac (-4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F02AtanH4 = N3.frac (3286179036483619862018135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d0fe994c0918b786
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4262996384067818713761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4262996384067818713761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH5) = N3.frac (-4262996384067818713761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4262996384067818713761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3286179036483619862018135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH5)) = N3.frac (3286179036483619862018135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3286179036483619862018135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3286179036483619862018135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH5)) = q11EdgeS005G034082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F02AtanDown ^ 2) 4 1 q11EdgeS005G034082F02AtanH5 q11EdgeS005G034082F02AtanH4 q11EdgeS005G034082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_44dd9dd2eee0b2e8 : q11EdgeS005G034082F02AtanH3 = N3.frac (993886510615050869612011545951146989847510024391) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanH3_exact : hsum (-q11EdgeS005G034082F02AtanDown ^ 2) 3 3 = q11EdgeS005G034082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65291625681 : Int) * (-65291625681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02AtanDown ^ 2) = (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) := pow_two q11EdgeS005G034082F02AtanDown
  have hBridge8 : (q11EdgeS005G034082F02AtanDown ^ 2) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F02AtanDown ^ 2)) = N3.frac (-4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F02AtanH3 = N3.frac (993886510615050869612011545951146989847510024391) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_44dd9dd2eee0b2e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F02AtanH4 = N3.frac (3286179036483619862018135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d0fe994c0918b786
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4262996384067818713761 : Int) * (3286179036483619862018135 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1556552149992126664717396648756798023706228415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH4) = N3.frac (-1556552149992126664717396648756798023706228415) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1556552149992126664717396648756798023706228415 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (993886510615050869612011545951146989847510024391 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH4)) = N3.frac (993886510615050869612011545951146989847510024391) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (993886510615050869612011545951146989847510024391 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (993886510615050869612011545951146989847510024391 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH4)) = q11EdgeS005G034082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F02AtanDown ^ 2) 3 2 q11EdgeS005G034082F02AtanH4 q11EdgeS005G034082F02AtanH3 q11EdgeS005G034082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7f6cfa9ab06b1c50 : q11EdgeS005G034082F02AtanH2 = N3.frac (2104553201806864928640372895949620536342268024020595609702423704143460413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanH2_exact : hsum (-q11EdgeS005G034082F02AtanDown ^ 2) 2 4 = q11EdgeS005G034082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65291625681 : Int) * (-65291625681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02AtanDown ^ 2) = (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) := pow_two q11EdgeS005G034082F02AtanDown
  have hBridge8 : (q11EdgeS005G034082F02AtanDown ^ 2) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F02AtanDown ^ 2)) = N3.frac (-4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F02AtanH2 = N3.frac (2104553201806864928640372895949620536342268024020595609702423704143460413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7f6cfa9ab06b1c50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F02AtanH3 = N3.frac (993886510615050869612011545951146989847510024391) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_44dd9dd2eee0b2e8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4262996384067818713761 : Int) * (993886510615050869612011545951146989847510024391 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-4236934600925743577906381926340660602534707881576689857526751357344551 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH3) = N3.frac (-4236934600925743577906381926340660602534707881576689857526751357344551) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-4236934600925743577906381926340660602534707881576689857526751357344551 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2104553201806864928640372895949620536342268024020595609702423704143460413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH3)) = N3.frac (2104553201806864928640372895949620536342268024020595609702423704143460413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2104553201806864928640372895949620536342268024020595609702423704143460413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2104553201806864928640372895949620536342268024020595609702423704143460413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH3)) = q11EdgeS005G034082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F02AtanDown ^ 2) 2 3 q11EdgeS005G034082F02AtanH3 q11EdgeS005G034082F02AtanH2 q11EdgeS005G034082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_02751bda9160ead8 : q11EdgeS005G034082F02AtanH1 = N3.frac (3185409145172288131956812722196717709652909780702866666406965132775417335958455272332682480527081) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanH1_exact : hsum (-q11EdgeS005G034082F02AtanDown ^ 2) 1 5 = q11EdgeS005G034082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65291625681 : Int) * (-65291625681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02AtanDown ^ 2) = (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) := pow_two q11EdgeS005G034082F02AtanDown
  have hBridge8 : (q11EdgeS005G034082F02AtanDown ^ 2) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F02AtanDown ^ 2)) = N3.frac (-4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F02AtanH1 = N3.frac (3185409145172288131956812722196717709652909780702866666406965132775417335958455272332682480527081) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_02751bda9160ead8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F02AtanH2 = N3.frac (2104553201806864928640372895949620536342268024020595609702423704143460413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7f6cfa9ab06b1c50
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4262996384067818713761 : Int) * (2104553201806864928640372895949620536342268024020595609702423704143460413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-8971702689381015548358463532445091732937939124189387798734303412822599505445393283429281843293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH2) = N3.frac (-8971702689381015548358463532445091732937939124189387798734303412822599505445393283429281843293) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-8971702689381015548358463532445091732937939124189387798734303412822599505445393283429281843293 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3185409145172288131956812722196717709652909780702866666406965132775417335958455272332682480527081 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH2)) = N3.frac (3185409145172288131956812722196717709652909780702866666406965132775417335958455272332682480527081) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3185409145172288131956812722196717709652909780702866666406965132775417335958455272332682480527081 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3185409145172288131956812722196717709652909780702866666406965132775417335958455272332682480527081 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH2)) = q11EdgeS005G034082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F02AtanDown ^ 2) 1 4 q11EdgeS005G034082F02AtanH2 q11EdgeS005G034082F02AtanH1 q11EdgeS005G034082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a706779f87ef822d : q11EdgeS005G034082F02AtanH0 = N3.frac (966338970123277959219033508539958510619918222724368864640777525604188955706371865669252639083627938651812890493577325693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanH0_exact : hsum (-q11EdgeS005G034082F02AtanDown ^ 2) 0 6 = q11EdgeS005G034082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65291625681 : Int) * (-65291625681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F02AtanDown ^ 2) = (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) := pow_two q11EdgeS005G034082F02AtanDown
  have hBridge8 : (q11EdgeS005G034082F02AtanDown ^ 2) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F02AtanDown ^ 2)) = N3.frac (-4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F02AtanH0 = N3.frac (966338970123277959219033508539958510619918222724368864640777525604188955706371865669252639083627938651812890493577325693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a706779f87ef822d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F02AtanH1 = N3.frac (3185409145172288131956812722196717709652909780702866666406965132775417335958455272332682480527081) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_02751bda9160ead8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4262996384067818713761 : Int) * (3185409145172288131956812722196717709652909780702866666406965132775417335958455272332682480527081 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4526462555882008571522039527580133537246552899899741257468423876425628743319403795994881436736382737662423187582620547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH1) = N3.frac (-4526462555882008571522039527580133537246552899899741257468423876425628743319403795994881436736382737662423187582620547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4526462555882008571522039527580133537246552899899741257468423876425628743319403795994881436736382737662423187582620547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966338970123277959219033508539958510619918222724368864640777525604188955706371865669252639083627938651812890493577325693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH1)) = N3.frac (966338970123277959219033508539958510619918222724368864640777525604188955706371865669252639083627938651812890493577325693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966338970123277959219033508539958510619918222724368864640777525604188955706371865669252639083627938651812890493577325693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966338970123277959219033508539958510619918222724368864640777525604188955706371865669252639083627938651812890493577325693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082F02AtanDown ^ 2)) * q11EdgeS005G034082F02AtanH1)) = q11EdgeS005G034082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F02AtanDown ^ 2) 0 5 q11EdgeS005G034082F02AtanH1 q11EdgeS005G034082F02AtanH0 q11EdgeS005G034082F02AtanH1_exact hBridge33
theorem q11EdgeS005G034082F02AtanP0_exact : (q11EdgeS005G034082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G034082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e3c9317a0e5756e6 : q11EdgeS005G034082F02AtanP1 = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanP1_exact : (q11EdgeS005G034082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G034082F02AtanP1 = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e3c9317a0e5756e6
  have hBridge2 : q11EdgeS005G034082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65291625681 : Int) * (-65291625681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F02AtanDown ^ 2) = (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) := pow_two q11EdgeS005G034082F02AtanDown
  have hBridge10 : (q11EdgeS005G034082F02AtanDown ^ 2) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4262996384067818713761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F02AtanP0 * (q11EdgeS005G034082F02AtanDown ^ 2)) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4262996384067818713761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4262996384067818713761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F02AtanP0 * (q11EdgeS005G034082F02AtanDown ^ 2)) = q11EdgeS005G034082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F02AtanDown ^ 2) 0 q11EdgeS005G034082F02AtanP0 q11EdgeS005G034082F02AtanP1 q11EdgeS005G034082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7447b3dd029109bd : q11EdgeS005G034082F02AtanP2 = N3.frac (18173138170575297319065947458384196450765121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanP2_exact : (q11EdgeS005G034082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G034082F02AtanP2 = N3.frac (18173138170575297319065947458384196450765121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7447b3dd029109bd
  have hBridge2 : q11EdgeS005G034082F02AtanP1 = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e3c9317a0e5756e6
  have hBridge3 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65291625681 : Int) * (-65291625681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F02AtanDown ^ 2) = (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) := pow_two q11EdgeS005G034082F02AtanDown
  have hBridge10 : (q11EdgeS005G034082F02AtanDown ^ 2) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4262996384067818713761 : Int) * (4262996384067818713761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (18173138170575297319065947458384196450765121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F02AtanP1 * (q11EdgeS005G034082F02AtanDown ^ 2)) = N3.frac (18173138170575297319065947458384196450765121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18173138170575297319065947458384196450765121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (18173138170575297319065947458384196450765121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F02AtanP1 * (q11EdgeS005G034082F02AtanDown ^ 2)) = q11EdgeS005G034082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F02AtanDown ^ 2) 1 q11EdgeS005G034082F02AtanP1 q11EdgeS005G034082F02AtanP2 q11EdgeS005G034082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_23b6fba17d4e321a : q11EdgeS005G034082F02AtanP3 = N3.frac (77472022308327346526632377554205024130919768134982895870541530081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanP3_exact : (q11EdgeS005G034082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G034082F02AtanP3 = N3.frac (77472022308327346526632377554205024130919768134982895870541530081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_23b6fba17d4e321a
  have hBridge2 : q11EdgeS005G034082F02AtanP2 = N3.frac (18173138170575297319065947458384196450765121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7447b3dd029109bd
  have hBridge3 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65291625681 : Int) * (-65291625681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F02AtanDown ^ 2) = (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) := pow_two q11EdgeS005G034082F02AtanDown
  have hBridge10 : (q11EdgeS005G034082F02AtanDown ^ 2) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18173138170575297319065947458384196450765121 : Int) * (4262996384067818713761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (77472022308327346526632377554205024130919768134982895870541530081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F02AtanP2 * (q11EdgeS005G034082F02AtanDown ^ 2)) = N3.frac (77472022308327346526632377554205024130919768134982895870541530081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77472022308327346526632377554205024130919768134982895870541530081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (77472022308327346526632377554205024130919768134982895870541530081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F02AtanP2 * (q11EdgeS005G034082F02AtanDown ^ 2)) = q11EdgeS005G034082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F02AtanDown ^ 2) 2 q11EdgeS005G034082F02AtanP2 q11EdgeS005G034082F02AtanP3 q11EdgeS005G034082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6815315abed40765 : q11EdgeS005G034082F02AtanP4 = N3.frac (330262950966820864236763044011677120641367225946993454542769968682805352044626310144641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanP4_exact : (q11EdgeS005G034082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G034082F02AtanP4 = N3.frac (330262950966820864236763044011677120641367225946993454542769968682805352044626310144641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6815315abed40765
  have hBridge2 : q11EdgeS005G034082F02AtanP3 = N3.frac (77472022308327346526632377554205024130919768134982895870541530081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_23b6fba17d4e321a
  have hBridge3 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65291625681 : Int) * (-65291625681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F02AtanDown ^ 2) = (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) := pow_two q11EdgeS005G034082F02AtanDown
  have hBridge10 : (q11EdgeS005G034082F02AtanDown ^ 2) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77472022308327346526632377554205024130919768134982895870541530081 : Int) * (4262996384067818713761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (330262950966820864236763044011677120641367225946993454542769968682805352044626310144641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F02AtanP3 * (q11EdgeS005G034082F02AtanDown ^ 2)) = N3.frac (330262950966820864236763044011677120641367225946993454542769968682805352044626310144641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (330262950966820864236763044011677120641367225946993454542769968682805352044626310144641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (330262950966820864236763044011677120641367225946993454542769968682805352044626310144641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F02AtanP3 * (q11EdgeS005G034082F02AtanDown ^ 2)) = q11EdgeS005G034082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F02AtanDown ^ 2) 3 q11EdgeS005G034082F02AtanP3 q11EdgeS005G034082F02AtanP4 q11EdgeS005G034082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0f5b0a3310af84fb : q11EdgeS005G034082F02AtanP5 = N3.frac (1407909765763124656754557778886448093684691220814473621019682511090769140380255077150660447804053018487104801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanP5_exact : (q11EdgeS005G034082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G034082F02AtanP5 = N3.frac (1407909765763124656754557778886448093684691220814473621019682511090769140380255077150660447804053018487104801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0f5b0a3310af84fb
  have hBridge2 : q11EdgeS005G034082F02AtanP4 = N3.frac (330262950966820864236763044011677120641367225946993454542769968682805352044626310144641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6815315abed40765
  have hBridge3 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65291625681 : Int) * (-65291625681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F02AtanDown ^ 2) = (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) := pow_two q11EdgeS005G034082F02AtanDown
  have hBridge10 : (q11EdgeS005G034082F02AtanDown ^ 2) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (330262950966820864236763044011677120641367225946993454542769968682805352044626310144641 : Int) * (4262996384067818713761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1407909765763124656754557778886448093684691220814473621019682511090769140380255077150660447804053018487104801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F02AtanP4 * (q11EdgeS005G034082F02AtanDown ^ 2)) = N3.frac (1407909765763124656754557778886448093684691220814473621019682511090769140380255077150660447804053018487104801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1407909765763124656754557778886448093684691220814473621019682511090769140380255077150660447804053018487104801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1407909765763124656754557778886448093684691220814473621019682511090769140380255077150660447804053018487104801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F02AtanP4 * (q11EdgeS005G034082F02AtanDown ^ 2)) = q11EdgeS005G034082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F02AtanDown ^ 2) 4 q11EdgeS005G034082F02AtanP4 q11EdgeS005G034082F02AtanP5 q11EdgeS005G034082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_612aa4ba8c0d9d42 : q11EdgeS005G034082F02AtanP6 = N3.frac (6001914240541970041691526895737398499219967863076232766962379369397807782386578359111687057973946370736540069968484585768627866561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanP6_exact : (q11EdgeS005G034082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G034082F02AtanP6 = N3.frac (6001914240541970041691526895737398499219967863076232766962379369397807782386578359111687057973946370736540069968484585768627866561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_612aa4ba8c0d9d42
  have hBridge2 : q11EdgeS005G034082F02AtanP5 = N3.frac (1407909765763124656754557778886448093684691220814473621019682511090769140380255077150660447804053018487104801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0f5b0a3310af84fb
  have hBridge3 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65291625681 : Int) * (-65291625681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4262996384067818713761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F02AtanDown ^ 2) = (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanDown) := pow_two q11EdgeS005G034082F02AtanDown
  have hBridge10 : (q11EdgeS005G034082F02AtanDown ^ 2) = N3.frac (4262996384067818713761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1407909765763124656754557778886448093684691220814473621019682511090769140380255077150660447804053018487104801 : Int) * (4262996384067818713761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6001914240541970041691526895737398499219967863076232766962379369397807782386578359111687057973946370736540069968484585768627866561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F02AtanP5 * (q11EdgeS005G034082F02AtanDown ^ 2)) = N3.frac (6001914240541970041691526895737398499219967863076232766962379369397807782386578359111687057973946370736540069968484585768627866561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6001914240541970041691526895737398499219967863076232766962379369397807782386578359111687057973946370736540069968484585768627866561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6001914240541970041691526895737398499219967863076232766962379369397807782386578359111687057973946370736540069968484585768627866561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F02AtanP5 * (q11EdgeS005G034082F02AtanDown ^ 2)) = q11EdgeS005G034082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F02AtanDown ^ 2) 5 q11EdgeS005G034082F02AtanP5 q11EdgeS005G034082F02AtanP6 q11EdgeS005G034082F02AtanP5_exact hBridge19
def q11EdgeS005G034082F02AtanSeries : QI := ⟨((-247896268871145457374519199863109786218555052044477035457874909085970751358550620217835555170966963105798082594308926572221717212427310990548679983622034961 : Rat) / (5005 * 2 ^ 507)), ((-247896268868936444356764850789271027059829882301625962829314632271709633756701989428423765985113277117909542914073873719859118591854309794950176514053728751 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G034082F02AtanShifted : QI := ⟨((25352468613176248887982004468779587431547512759648944076234855153039272397948805632247772905503260284524420192795120436572082577744981542577550817983396498609375288430783 : Rat) / (477313995361328125 * 2 ^ 507)), ((25352468613386916786345926491782586528793269808980832167351990766959024104579300928108635970890134235632339502805113735182472927248685743644635450478839675490342311882561 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G034082F02AtanPositive : QI := ⟨((288793757765471819785553062058909124312806025084844126571360334627363582695885945011135693831896966343342769356757780883011825242506795151091472567894301385483574242644159 : Rat) / (477313995361328125 * 2 ^ 507)), ((288793757765682487684916942577549342041607935358823361693534861198341777961559645464303755972662587617887625117701071929824131354587308321604427095959334185913852135272257 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G034082F02AtanValue : QI := ⟨((198465796379 : Rat) / 137438953472), ((793863185517 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_68d6aa653fa34a9c : q11EdgeS005G034082F02AtanSeries.lo = N3.frac (-247896268871145457374519199863109786218555052044477035457874909085970751358550620217835555170966963105798082594308926572221717212427310990548679983622034961) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41ff7f9f9d95d66a : q11EdgeS005G034082F02AtanSeries.hi = N3.frac (-247896268868936444356764850789271027059829882301625962829314632271709633756701989428423765985113277117909542914073873719859118591854309794950176514053728751) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanSeries_exact : atser q11EdgeS005G034082F02AtanRatio = q11EdgeS005G034082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082F02AtanRatio q11EdgeS005G034082F02AtanDown q11EdgeS005G034082F02AtanUp q11EdgeS005G034082F02AtanH0 q11EdgeS005G034082F02AtanP6 q11EdgeS005G034082F02AtanSeries
    q11EdgeS005G034082F02AtanDown_exact q11EdgeS005G034082F02AtanUp_exact q11EdgeS005G034082F02AtanH0_exact q11EdgeS005G034082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F02AtanDown = N3.frac (-65291625681) (549755813888) := by simp only [q11EdgeS005G034082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082F02AtanUp = N3.frac (-130583251361) (1099511627776) := by simp only [q11EdgeS005G034082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082F02AtanH0 = N3.frac (966338970123277959219033508539958510619918222724368864640777525604188955706371865669252639083627938651812890493577325693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a706779f87ef822d
  have hBridge7 : q11EdgeS005G034082F02AtanP6 = N3.frac (6001914240541970041691526895737398499219967863076232766962379369397807782386578359111687057973946370736540069968484585768627866561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_612aa4ba8c0d9d42
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-65291625681 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G034082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-65291625681 : Int) * (966338970123277959219033508539958510619918222724368864640777525604188955706371865669252639083627938651812890493577325693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-63093842318252106938046718930187087906665963860950279947096602730546098661574720799866457862069626225927799038157294083776379921933 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanH0) = N3.frac (-63093842318252106938046718930187087906665963860950279947096602730546098661574720799866457862069626225927799038157294083776379921933) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G034082F02AtanDown) = N3.frac (65291625681) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-65291625681) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (65291625681 : Int) * (6001914240541970041691526895737398499219967863076232766962379369397807782386578359111687057973946370736540069968484585768627866561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (391874737962929702532439138145830137283801312196822850988134577195838492109573179061495467061647052688498626517439845040823590336486428753041 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G034082F02AtanDown) * q11EdgeS005G034082F02AtanP6) = N3.frac (391874737962929702532439138145830137283801312196822850988134577195838492109573179061495467061647052688498626517439845040823590336486428753041) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (391874737962929702532439138145830137283801312196822850988134577195838492109573179061495467061647052688498626517439845040823590336486428753041 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (391874737962929702532439138145830137283801312196822850988134577195838492109573179061495467061647052688498626517439845040823590336486428753041 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G034082F02AtanDown) * q11EdgeS005G034082F02AtanP6) / (13 : Rat)) = N3.frac (391874737962929702532439138145830137283801312196822850988134577195838492109573179061495467061647052688498626517439845040823590336486428753041) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-63093842318252106938046718930187087906665963860950279947096602730546098661574720799866457862069626225927799038157294083776379921933 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (391874737962929702532439138145830137283801312196822850988134577195838492109573179061495467061647052688498626517439845040823590336486428753041 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-247896268871145457374519199863109786218555052044477035457874909085970751358550620217835555170966963105798082594308926572221717212427310990548679983622034961 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanH0) - (((-q11EdgeS005G034082F02AtanDown) * q11EdgeS005G034082F02AtanP6) / (13 : Rat))) = N3.frac (-247896268871145457374519199863109786218555052044477035457874909085970751358550620217835555170966963105798082594308926572221717212427310990548679983622034961) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-63093842318252106938046718930187087906665963860950279947096602730546098661574720799866457862069626225927799038157294083776379921933 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (391874737962929702532439138145830137283801312196822850988134577195838492109573179061495467061647052688498626517439845040823590336486428753041 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-247896268870843713826287743992159808082182762838768508447483355490709887734109824578911183823089611596160614363738782629803288531745876825989585433482193391 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanH0) + (((-q11EdgeS005G034082F02AtanDown) * q11EdgeS005G034082F02AtanP6) / (13 : Rat))) = N3.frac (-247896268870843713826287743992159808082182762838768508447483355490709887734109824578911183823089611596160614363738782629803288531745876825989585433482193391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-130583251361 : Int) * 549755813888 - (-65291625681 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G034082F02AtanUp - q11EdgeS005G034082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-247896268870843713826287743992159808082182762838768508447483355490709887734109824578911183823089611596160614363738782629803288531745876825989585433482193391 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-247896268868936444356764850789271027059829882301625962829314632271709633756701989428423765985113277117909542914073873719859118591854309794950176514053728751 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanH0) + (((-q11EdgeS005G034082F02AtanDown) * q11EdgeS005G034082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G034082F02AtanUp - q11EdgeS005G034082F02AtanDown)) = N3.frac (-247896268868936444356764850789271027059829882301625962829314632271709633756701989428423765985113277117909542914073873719859118591854309794950176514053728751) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G034082F02AtanSeries.lo = N3.frac (-247896268871145457374519199863109786218555052044477035457874909085970751358550620217835555170966963105798082594308926572221717212427310990548679983622034961) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68d6aa653fa34a9c
  have hBridge53 : q11EdgeS005G034082F02AtanSeries.hi = N3.frac (-247896268868936444356764850789271027059829882301625962829314632271709633756701989428423765985113277117909542914073873719859118591854309794950176514053728751) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_41ff7f9f9d95d66a
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-247896268871145457374519199863109786218555052044477035457874909085970751358550620217835555170966963105798082594308926572221717212427310990548679983622034961 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-247896268871145457374519199863109786218555052044477035457874909085970751358550620217835555170966963105798082594308926572221717212427310990548679983622034961 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanH0) - (((-q11EdgeS005G034082F02AtanDown) * q11EdgeS005G034082F02AtanP6) / (13 : Rat))) = q11EdgeS005G034082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-247896268868936444356764850789271027059829882301625962829314632271709633756701989428423765985113277117909542914073873719859118591854309794950176514053728751 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-247896268868936444356764850789271027059829882301625962829314632271709633756701989428423765985113277117909542914073873719859118591854309794950176514053728751 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G034082F02AtanDown * q11EdgeS005G034082F02AtanH0) + (((-q11EdgeS005G034082F02AtanDown) * q11EdgeS005G034082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G034082F02AtanUp - q11EdgeS005G034082F02AtanDown)) = q11EdgeS005G034082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8e80bcb613bc1a58 : q11EdgeS005G034082F02AtanShifted.lo = N3.frac (25352468613176248887982004468779587431547512759648944076234855153039272397948805632247772905503260284524420192795120436572082577744981542577550817983396498609375288430783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47d4c9a3b24c18b5 : q11EdgeS005G034082F02AtanShifted.hi = N3.frac (25352468613386916786345926491782586528793269808980832167351990766959024104579300928108635970890134235632339502805113735182472927248685743644635450478839675490342311882561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanShifted_exact : atanS q11EdgeS005G034082F02AtanReduced = q11EdgeS005G034082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082F02AtanReduced q11EdgeS005G034082F02AtanRatio q11EdgeS005G034082F02AtanIndex q11EdgeS005G034082F02AtanSeries q11EdgeS005G034082F02AtanShifted
    q11EdgeS005G034082F02AtanIndex_exact q11EdgeS005G034082F02AtanRatio_exact q11EdgeS005G034082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082F02AtanSeries.lo = N3.frac (-247896268871145457374519199863109786218555052044477035457874909085970751358550620217835555170966963105798082594308926572221717212427310990548679983622034961) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68d6aa653fa34a9c
  have hBridge9 : q11EdgeS005G034082F02AtanSeries.hi = N3.frac (-247896268868936444356764850789271027059829882301625962829314632271709633756701989428423765985113277117909542914073873719859118591854309794950176514053728751) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_41ff7f9f9d95d66a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-247896268871145457374519199863109786218555052044477035457874909085970751358550620217835555170966963105798082594308926572221717212427310990548679983622034961 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (25352468613176248887982004468779587431547512759648944076234855153039272397948805632247772905503260284524420192795120436572082577744981542577550817983396498609375288430783 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G034082F02AtanSeries.lo) = N3.frac (25352468613176248887982004468779587431547512759648944076234855153039272397948805632247772905503260284524420192795120436572082577744981542577550817983396498609375288430783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-247896268868936444356764850789271027059829882301625962829314632271709633756701989428423765985113277117909542914073873719859118591854309794950176514053728751 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (25352468613386916786345926491782586528793269808980832167351990766959024104579300928108635970890134235632339502805113735182472927248685743644635450478839675490342311882561 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G034082F02AtanSeries.hi) = N3.frac (25352468613386916786345926491782586528793269808980832167351990766959024104579300928108635970890134235632339502805113735182472927248685743644635450478839675490342311882561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082F02AtanShifted.lo = N3.frac (25352468613176248887982004468779587431547512759648944076234855153039272397948805632247772905503260284524420192795120436572082577744981542577550817983396498609375288430783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e80bcb613bc1a58
  have hBridge21 : q11EdgeS005G034082F02AtanShifted.hi = N3.frac (25352468613386916786345926491782586528793269808980832167351990766959024104579300928108635970890134235632339502805113735182472927248685743644635450478839675490342311882561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47d4c9a3b24c18b5
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (25352468613176248887982004468779587431547512759648944076234855153039272397948805632247772905503260284524420192795120436572082577744981542577550817983396498609375288430783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (25352468613176248887982004468779587431547512759648944076234855153039272397948805632247772905503260284524420192795120436572082577744981542577550817983396498609375288430783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G034082F02AtanSeries.lo) = q11EdgeS005G034082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (25352468613386916786345926491782586528793269808980832167351990766959024104579300928108635970890134235632339502805113735182472927248685743644635450478839675490342311882561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (25352468613386916786345926491782586528793269808980832167351990766959024104579300928108635970890134235632339502805113735182472927248685743644635450478839675490342311882561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G034082F02AtanSeries.hi) = q11EdgeS005G034082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2c118113ab91e6b4 : q11EdgeS005G034082F02AtanPositive.lo = N3.frac (288793757765471819785553062058909124312806025084844126571360334627363582695885945011135693831896966343342769356757780883011825242506795151091472567894301385483574242644159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d383460babf10101 : q11EdgeS005G034082F02AtanPositive.hi = N3.frac (288793757765682487684916942577549342041607935358823361693534861198341777961559645464303755972662587617887625117701071929824131354587308321604427095959334185913852135272257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F02AtanPositive_exact : atanP q11EdgeS005G034082F02AtanMagnitude = q11EdgeS005G034082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082F02AtanMagnitude q11EdgeS005G034082F02AtanReduced q11EdgeS005G034082F02AtanShifted q11EdgeS005G034082F02AtanPositive
    q11EdgeS005G034082F02AtanReduced_exact q11EdgeS005G034082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F02AtanMagnitude = N3.frac (661470132249974911806869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 84305063489450000000000 < (661470132249974911806869 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082F02AtanShifted.lo = N3.frac (25352468613176248887982004468779587431547512759648944076234855153039272397948805632247772905503260284524420192795120436572082577744981542577550817983396498609375288430783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e80bcb613bc1a58
  have hBridge24 : q11EdgeS005G034082F02AtanShifted.hi = N3.frac (25352468613386916786345926491782586528793269808980832167351990766959024104579300928108635970890134235632339502805113735182472927248685743644635450478839675490342311882561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47d4c9a3b24c18b5
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (25352468613386916786345926491782586528793269808980832167351990766959024104579300928108635970890134235632339502805113735182472927248685743644635450478839675490342311882561 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (288793757765471819785553062058909124312806025084844126571360334627363582695885945011135693831896966343342769356757780883011825242506795151091472567894301385483574242644159 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082F02AtanShifted.hi) = N3.frac (288793757765471819785553062058909124312806025084844126571360334627363582695885945011135693831896966343342769356757780883011825242506795151091472567894301385483574242644159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (25352468613176248887982004468779587431547512759648944076234855153039272397948805632247772905503260284524420192795120436572082577744981542577550817983396498609375288430783 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (288793757765682487684916942577549342041607935358823361693534861198341777961559645464303755972662587617887625117701071929824131354587308321604427095959334185913852135272257 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082F02AtanShifted.lo) = N3.frac (288793757765682487684916942577549342041607935358823361693534861198341777961559645464303755972662587617887625117701071929824131354587308321604427095959334185913852135272257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082F02AtanPositive.lo = N3.frac (288793757765471819785553062058909124312806025084844126571360334627363582695885945011135693831896966343342769356757780883011825242506795151091472567894301385483574242644159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c118113ab91e6b4
  have hBridge46 : q11EdgeS005G034082F02AtanPositive.hi = N3.frac (288793757765682487684916942577549342041607935358823361693534861198341777961559645464303755972662587617887625117701071929824131354587308321604427095959334185913852135272257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d383460babf10101
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (288793757765471819785553062058909124312806025084844126571360334627363582695885945011135693831896966343342769356757780883011825242506795151091472567894301385483574242644159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (288793757765471819785553062058909124312806025084844126571360334627363582695885945011135693831896966343342769356757780883011825242506795151091472567894301385483574242644159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082F02AtanShifted.hi) = q11EdgeS005G034082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (288793757765682487684916942577549342041607935358823361693534861198341777961559645464303755972662587617887625117701071929824131354587308321604427095959334185913852135272257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (288793757765682487684916942577549342041607935358823361693534861198341777961559645464303755972662587617887625117701071929824131354587308321604427095959334185913852135272257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082F02AtanShifted.lo) = q11EdgeS005G034082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082F02AtanValue_exact : atanI q11EdgeS005G034082F02AtanArgument = q11EdgeS005G034082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082F02AtanArgument q11EdgeS005G034082F02AtanMagnitude q11EdgeS005G034082F02AtanPositive q11EdgeS005G034082F02AtanValue
    q11EdgeS005G034082F02AtanMagnitude_exact q11EdgeS005G034082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F02AtanArgument = N3.frac (661470132249974911806869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 84305063489450000000000 ≤ (661470132249974911806869 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G034082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082F02AtanPositive.lo = N3.frac (288793757765471819785553062058909124312806025084844126571360334627363582695885945011135693831896966343342769356757780883011825242506795151091472567894301385483574242644159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c118113ab91e6b4
  have hBridge10 : q11EdgeS005G034082F02AtanPositive.hi = N3.frac (288793757765682487684916942577549342041607935358823361693534861198341777961559645464303755972662587617887625117701071929824131354587308321604427095959334185913852135272257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d383460babf10101
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1587726371032 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (288793757765471819785553062058909124312806025084844126571360334627363582695885945011135693831896966343342769356757780883011825242506795151091472567894301385483574242644159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 121932566144722852996925358613941648686066606936865246927414169439880021911778581938923725092091455321316480234111147221222760231498101847861883394928772440225656428560384 rfl
  have hInt13 : (288793757765471819785553062058909124312806025084844126571360334627363582695885945011135693831896966343342769356757780883011825242506795151091472567894301385483574242644159 : Int) * 1099511627776 < ((1587726371032 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 78059132982720873314305286315527757525411584474823464881226862021559793163970882748463565094568094319066672281250646667951218882419822862000290440335227559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS005G034082F02AtanPositive.lo) = N3.frac (1587726371032) 1099511627776 := root129_rdn_cert (1587726371032 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1587726371034 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (288793757765682487684916942577549342041607935358823361693534861198341777961559645464303755972662587617887625117701071929824131354587308321604427095959334185913852135272257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153572671967009950675775618778514326075795361530720477937172215142107369372273977740263929380182056922822391825875062574087715197685455185853799547591371359772639003410431 rfl
  have hInt17 : (288793757765682487684916942577549342041607935358823361693534861198341777961559645464303755972662587617887625117701071929824131354587308321604427095959334185913852135272257 : Int) * 1099511627776 ≤ (1587726371034 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46419027160433775635455026150955080135682829880968233871468816319332445703475486947123360806477492717560760689486731315086263916232469524008374287672628640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS005G034082F02AtanPositive.hi) = N3.frac (1587726371034) 1099511627776 := root129_rup_cert (1587726371034 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G034082F02AtanValue.lo = N3.frac (198465796379) (137438953472) := by simp only [q11EdgeS005G034082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G034082F02AtanValue.hi = N3.frac (793863185517) (549755813888) := by simp only [q11EdgeS005G034082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1587726371032 : Int) * 137438953472 = (198465796379 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G034082F02AtanPositive.lo) = q11EdgeS005G034082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1587726371034 : Int) * 549755813888 = (793863185517 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G034082F02AtanPositive.hi) = q11EdgeS005G034082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G034082F02 : EV := ⟨⟨((173732800743 : Rat) / 1099511627776), ((86866400465 : Rat) / 549755813888)⟩, ⟨((1939321140625 : Rat) / 2199023255552), ((484830285195 : Rat) / 549755813888)⟩, ⟨((198465796379 : Rat) / 137438953472), ((793863185517 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G034082F02AtU_exact : edge q11EdgeS005G034082F02U q11EdgeS005G034082Y = q11EdgeS005G034082F02 := by
  refine q11Edge082_exact q11EdgeS005G034082F02U q11EdgeS005G034082Y q11EdgeS005G034082F02LogArgument q11EdgeS005G034082F02AtanArgument q11EdgeS005G034082F02LogValue q11EdgeS005G034082F02AtanValue q11EdgeS005G034082F02
    q11EdgeS005G034082F02LogArgument_exact q11EdgeS005G034082F02AtanArgument_exact q11EdgeS005G034082F02LogValue_exact q11EdgeS005G034082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F02U = N3.frac (661470132249974911806869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (276060572069952724405000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 276060572069952724405000 ≤ (661470132249974911806869 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G034082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082F02LogValue.lo = N3.frac (1939321140625) (1099511627776) := by simp only [q11EdgeS005G034082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082F02LogValue.hi = N3.frac (484830285195) (274877906944) := by simp only [q11EdgeS005G034082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1939321140625 : Int) * (2199023255552 : Int) = (1939321140625 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.lo) = N3.frac (1939321140625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (484830285195 : Int) * (549755813888 : Int) = (484830285195 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.hi) = N3.frac (484830285195) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082F02AtanValue.lo = N3.frac (198465796379) (137438953472) := by simp only [q11EdgeS005G034082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082F02AtanValue.hi = N3.frac (793863185517) (549755813888) := by simp only [q11EdgeS005G034082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1939321140625 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-259702114927 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.lo) - (1 : Rat)) = N3.frac (-259702114927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (661470132249974911806869 : Int) * (-259702114927 : Int) * (607063617922814963499814942146560000 : Int) = (-171785192306360873638934182266033563 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.lo) - (1 : Rat))) = N3.frac (-171785192306360873638934182266033563) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (59283556437774898779278802944 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (198465796379 : Int) * (59283556437774898779278802944 : Int) = (26143236819087267054221171875 : Int) * 55212114413990544881 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082F02AtanValue.lo) = N3.frac (26143236819087267054221171875) (59283556437774898779278802944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (59283556437774898779278802944 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-171785192306360873638934182266033563 : Int) * 59283556437774898779278802944 + (26143236819087267054221171875 : Int) * 607063617922814963499814942146560000) * (607063617922814963499814942146560000 : Int) = (95921552721092740996290617733966437 : Int) * 607063617922814963499814942146560000 * 59283556437774898779278802944 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F02AtanValue.lo)) = N3.frac (95921552721092740996290617733966437) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((484830285195 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-64925528693 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.hi) - (1 : Rat)) = N3.frac (-64925528693) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (151765904480703740874953735536640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (661470132249974911806869 : Int) * (-64925528693 : Int) * (151765904480703740874953735536640000 : Int) = (-42946298050958250785047017733992217 : Int) * 276060572069952724405000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.hi) - (1 : Rat))) = N3.frac (-42946298050958250785047017733992217) (151765904480703740874953735536640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (793863185517 : Int) * (237134225751099595117115211776 : Int) = (104572947276480794878586953125 : Int) * 55212114413990544881 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082F02AtanValue.hi) = N3.frac (104572947276480794878586953125) (237134225751099595117115211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (151765904480703740874953735536640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (151765904480703740874953735536640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-42946298050958250785047017733992217 : Int) * 237134225751099595117115211776 + (104572947276480794878586953125 : Int) * 151765904480703740874953735536640000) * (151765904480703740874953735536640000 : Int) = (23980388205989457937248632266007783 : Int) * 151765904480703740874953735536640000 * 237134225751099595117115211776 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F02AtanValue.hi)) = N3.frac (23980388205989457937248632266007783) (151765904480703740874953735536640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt79 : (173732800743 : Int) * 607063617922814963499814942146560000 ≤ (95921552721092740996290617733966437 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (95921552721092740996290617733966437 : Int) * 1099511627776 < ((173732800743 : Int)+1) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F02AtanValue.lo))) = N3.frac (173732800743) 1099511627776 := root129_rdn_cert (173732800743 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (151765904480703740874953735536640000 : Nat) := by decide +kernel
  have hInt83 : ((173732800930 : Int)-1) * 151765904480703740874953735536640000 < (23980388205989457937248632266007783 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (23980388205989457937248632266007783 : Int) * 1099511627776 ≤ (173732800930 : Int) * 151765904480703740874953735536640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F02AtanValue.hi))) = N3.frac (173732800930) 1099511627776 := root129_rup_cert (173732800930 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082F02.g.lo = N3.frac (173732800743) (1099511627776) := by simp only [q11EdgeS005G034082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (173732800743 : Int) * 1099511627776 = (173732800743 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F02AtanValue.lo))) = q11EdgeS005G034082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082F02.g.hi = N3.frac (86866400465) (549755813888) := by simp only [q11EdgeS005G034082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (173732800930 : Int) * 549755813888 = (86866400465 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F02AtanValue.hi))) = q11EdgeS005G034082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082F02.l.lo = N3.frac (1939321140625) (2199023255552) := by simp only [q11EdgeS005G034082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1939321140625 : Int) * 2199023255552 = (1939321140625 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.lo) = q11EdgeS005G034082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082F02.l.hi = N3.frac (484830285195) (549755813888) := by simp only [q11EdgeS005G034082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (484830285195 : Int) * 549755813888 = (484830285195 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F02LogValue.hi) = q11EdgeS005G034082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082F02.a.lo = N3.frac (198465796379) (137438953472) := by simp only [q11EdgeS005G034082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (198465796379 : Int) * 137438953472 = (198465796379 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082F02AtanValue.lo = q11EdgeS005G034082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082F02.a.hi = N3.frac (793863185517) (549755813888) := by simp only [q11EdgeS005G034082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (793863185517 : Int) * 549755813888 = (793863185517 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082F02AtanValue.hi = q11EdgeS005G034082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082F02_exact : edge (q11EdgeS005G034082X + frequencyEdge 2) q11EdgeS005G034082Y = q11EdgeS005G034082F02 := by
  rw [q11EdgeS005G034082F02U_exact]
  exact q11EdgeS005G034082F02AtU_exact

end Li2Lean.P0.Q11Data
end
