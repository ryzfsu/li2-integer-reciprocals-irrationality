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

def q11EdgeS005G034082E0U : Rat := ((-28681297924906899205631 : Rat) / 276060572069952724405000)
def q11EdgeS005G034082E0LogArgument : Rat := ((7929960580617464212645608264989262138822108161 : Rat) / 76209439451589562229298702971681882604025000000)
def q11EdgeS005G034082E0AtanArgument : Rat := ((-28681297924906899205631 : Rat) / 84305063489450000000000)
theorem q11EdgeS005G034082E0U_exact : q11EdgeS005G034082X = q11EdgeS005G034082E0U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082E0U = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-28681297924906899205631 : Int) * 276060572069952724405000 = (-28681297924906899205631 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge6 : q11EdgeS005G034082X = q11EdgeS005G034082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G034082E0LogArgument_exact : q11EdgeS005G034082E0U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082E0LogArgument := by
  have hBridge1 : q11EdgeS005G034082E0U = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-28681297924906899205631 : Int) * (-28681297924906899205631 : Int) * (76209439451589562229298702971681882604025000000 : Int) = (822616850657268802384305764989262138822108161 : Int) * 276060572069952724405000 * 276060572069952724405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E0U * q11EdgeS005G034082E0U) = N3.frac (822616850657268802384305764989262138822108161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0U ^ 2) = (q11EdgeS005G034082E0U * q11EdgeS005G034082E0U) := pow_two q11EdgeS005G034082E0U
  have hBridge8 : (q11EdgeS005G034082E0U ^ 2) = N3.frac (822616850657268802384305764989262138822108161) (76209439451589562229298702971681882604025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((822616850657268802384305764989262138822108161 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 76209439451589562229298702971681882604025000000) * (76209439451589562229298702971681882604025000000 : Int) = (7929960580617464212645608264989262138822108161 : Int) * 76209439451589562229298702971681882604025000000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082E0U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (7929960580617464212645608264989262138822108161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082E0LogArgument = N3.frac (7929960580617464212645608264989262138822108161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7929960580617464212645608264989262138822108161 : Int) * 76209439451589562229298702971681882604025000000 = (7929960580617464212645608264989262138822108161 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082E0U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082E0AtanArgument_exact : q11EdgeS005G034082E0U / q11EdgeS005G034082Y = q11EdgeS005G034082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G034082E0U = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-28681297924906899205631 : Int) * 55212114413990544881 * (84305063489450000000000 : Int) = (-28681297924906899205631 : Int) * 276060572069952724405000 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E0U / q11EdgeS005G034082Y) = N3.frac (-28681297924906899205631) (84305063489450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082E0AtanArgument = N3.frac (-28681297924906899205631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-28681297924906899205631 : Int) * 84305063489450000000000 = (-28681297924906899205631 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082E0U / q11EdgeS005G034082Y) = q11EdgeS005G034082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082E0LogK : Int := -3
def q11EdgeS005G034082E0LogDown : Rat := ((915276000341 : Rat) / 1099511627776)
def q11EdgeS005G034082E0LogUp : Rat := ((457638000171 : Rat) / 549755813888)
def q11EdgeS005G034082E0LogY : Rat := ((-184235627435 : Rat) / 2014787628117)
theorem q11EdgeS005G034082E0LogK_exact : logRed q11EdgeS005G034082E0LogArgument = q11EdgeS005G034082E0LogK := by
  have hBridge1 : q11EdgeS005G034082E0LogArgument = N3.frac (7929960580617464212645608264989262138822108161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (76209439451589562229298702971681882604025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (18781744182398727851131565928590327992773741441 : Int) * 7929960580617464212645608264989262138822108161 + (-1954331275409437031443609287299542298790626366 : Int) * 76209439451589562229298702971681882604025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082E0LogArgument.num = (7929960580617464212645608264989262138822108161 : Int) ∧ q11EdgeS005G034082E0LogArgument.den = (76209439451589562229298702971681882604025000000 : Nat) := N3.canonical hInt2 (18781744182398727851131565928590327992773741441) (-1954331275409437031443609287299542298790626366) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 7929960580617464212645608264989262138822108161 := by decide +kernel
  have hInt6 : (7929960580617464212645608264989262138822108161 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 7929960580617464212645608264989262138822108161 = 152 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 155 ≤ 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hInt9 : (76209439451589562229298702971681882604025000000 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 76209439451589562229298702971681882604025000000 = 155 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9526179931448695278662337871460235325503125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7929960580617464212645608264989262138822108161 : Int) * 8 * (9526179931448695278662337871460235325503125000 : Int) = (7929960580617464212645608264989262138822108161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G034082E0LogArgument / pow2z (-3 : Int)) = N3.frac (7929960580617464212645608264989262138822108161) (9526179931448695278662337871460235325503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (9526179931448695278662337871460235325503125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (7929960580617464212645608264989262138822108161 : Int) * 3 ≤ (4 : Int) * 9526179931448695278662337871460235325503125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082E0LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (9526179931448695278662337871460235325503125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 9526179931448695278662337871460235325503125000 ≤ (7929960580617464212645608264989262138822108161 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G034082E0LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (152 : Int) - 155 = -3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082E0LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7929960580617464212645608264989262138822108161 : Int) - (Nat.log2 76209439451589562229298702971681882604025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G034082E0LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS005G034082E0LogDown_exact : rdn (q11EdgeS005G034082E0LogArgument / pow2z q11EdgeS005G034082E0LogK) = q11EdgeS005G034082E0LogDown := by
  have hInt1 : (-3 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G034082E0LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G034082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G034082E0LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G034082E0LogArgument = N3.frac (7929960580617464212645608264989262138822108161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9526179931448695278662337871460235325503125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7929960580617464212645608264989262138822108161 : Int) * 8 * (9526179931448695278662337871460235325503125000 : Int) = (7929960580617464212645608264989262138822108161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082E0LogArgument / pow2z q11EdgeS005G034082E0LogK) = N3.frac (7929960580617464212645608264989262138822108161) (9526179931448695278662337871460235325503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (9526179931448695278662337871460235325503125000 : Nat) := by decide +kernel
  have hInt18 : (915276000341 : Int) * 9526179931448695278662337871460235325503125000 ≤ (7929960580617464212645608264989262138822108161 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (7929960580617464212645608264989262138822108161 : Int) * 1099511627776 < ((915276000341 : Int)+1) * 9526179931448695278662337871460235325503125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G034082E0LogArgument / pow2z q11EdgeS005G034082E0LogK)) = N3.frac (915276000341) 1099511627776 := root129_rdn_cert (915276000341 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082E0LogDown = N3.frac (915276000341) (1099511627776) := by simp only [q11EdgeS005G034082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (915276000341 : Int) * 1099511627776 = (915276000341 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G034082E0LogArgument / pow2z q11EdgeS005G034082E0LogK)) = q11EdgeS005G034082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G034082E0LogUp_exact : rup (q11EdgeS005G034082E0LogArgument / pow2z q11EdgeS005G034082E0LogK) = q11EdgeS005G034082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G034082E0LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G034082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G034082E0LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G034082E0LogArgument = N3.frac (7929960580617464212645608264989262138822108161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9526179931448695278662337871460235325503125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7929960580617464212645608264989262138822108161 : Int) * 8 * (9526179931448695278662337871460235325503125000 : Int) = (7929960580617464212645608264989262138822108161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G034082E0LogArgument / pow2z q11EdgeS005G034082E0LogK) = N3.frac (7929960580617464212645608264989262138822108161) (9526179931448695278662337871460235325503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (9526179931448695278662337871460235325503125000 : Nat) := by decide +kernel
  have hInt25 : ((915276000342 : Int)-1) * 9526179931448695278662337871460235325503125000 < (7929960580617464212645608264989262138822108161 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (7929960580617464212645608264989262138822108161 : Int) * 1099511627776 ≤ (915276000342 : Int) * 9526179931448695278662337871460235325503125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G034082E0LogArgument / pow2z q11EdgeS005G034082E0LogK)) = N3.frac (915276000342) 1099511627776 := root129_rup_cert (915276000342 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G034082E0LogUp = N3.frac (457638000171) (549755813888) := by simp only [q11EdgeS005G034082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (915276000342 : Int) * 549755813888 = (457638000171 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G034082E0LogArgument / pow2z q11EdgeS005G034082E0LogK)) = q11EdgeS005G034082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G034082E0LogY_exact : logCoordinate q11EdgeS005G034082E0LogDown = q11EdgeS005G034082E0LogY := by
  have hBridge1 : q11EdgeS005G034082E0LogDown = N3.frac (915276000341) (1099511627776) := by simp only [q11EdgeS005G034082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((915276000341 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-184235627435 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082E0LogDown - (1 : Rat)) = N3.frac (-184235627435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((915276000341 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2014787628117 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082E0LogDown + (1 : Rat)) = N3.frac (2014787628117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-184235627435 : Int) * 1099511627776 * (2014787628117 : Int) = (-184235627435 : Int) * 1099511627776 * (2014787628117 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082E0LogDown - (1 : Rat)) / (q11EdgeS005G034082E0LogDown + (1 : Rat))) = N3.frac (-184235627435) (2014787628117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082E0LogDown = ((q11EdgeS005G034082E0LogDown - (1 : Rat)) / (q11EdgeS005G034082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082E0LogDown = N3.frac (-184235627435) (2014787628117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-184235627435 : Int) * 2014787628117 = (-184235627435 : Int) * 2014787628117 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082E0LogDown = q11EdgeS005G034082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082E0LogH0 : Rat := ((85113480697327990171870820448519250416973003231923626493013452853528615444896931456914030995347153636254187355304949548652348 : Rat) / 84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573)
def q11EdgeS005G034082E0LogH1 : Rat := ((7004708930928261354837814679927178453538205163689447562874478552786117835177536998863425041277047279 : Rat) / 20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757)
def q11EdgeS005G034082E0LogH2 : Rat := ((5181665765217933313842267865286434087952810464116239605444082176265594293088 : Rat) / 25753507244839656060601211503138901764899463429049390052398235719787400441065)
def q11EdgeS005G034082E0LogH3 : Rat := ((182450162548154982914770451455993714859107951290631 : Rat) / 1268842820753353526145718116519782851105043681843517)
def q11EdgeS005G034082E0LogH4 : Rat := ((4995393994254878522303956 : Rat) / 44653061050546593578622579)
def q11EdgeS005G034082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082E0LogP1 : Rat := ((33942766416368124679225 : Rat) / 4059369186413326688965689)
def q11EdgeS005G034082E0LogP2 : Rat := ((1152111391996127825053933721594654509146600625 : Rat) / 16478478191601993846048287227529647416948619244721)
def q11EdgeS005G034082E0LogP3 : Rat := ((39105847864161299378893827702073009307770643161468902183577309515625 : Rat) / 66892226609973132624938211696464679908829775140388026110125287583863377769)
def q11EdgeS005G034082E0LogP4 : Rat := ((1327360659567255310265655103863128675970010839950780225578804647662735776378427993250390625 : Rat) / 271540243511102517407808221814182308475843442694844010465845269609825167477702577053327040486367841)
def q11EdgeS005G034082E0LogP5 : Rat := ((45054292817967676855601818386049618018045528463583653339949808341441091406019175549838873722356310513934072265625 : Rat) / 1102282097380140837823666212394569477407839735541637174627020240753012907737322924659913043109827655773870091270480682007449)
def q11EdgeS005G034082E0LogP6 : Rat := ((1529267337174928860439185454941423173410235468340526098020936925177225961491907123153153970427944083287506826654869756495581172119140625 : Rat) / 4474569980839997655017902709951978519449158129548083593867747134172814007276947662944704076935627021887556284369901032793001420097533305826003417361)
theorem q11EdgeS005G034082E0LogH6_exact : hsum (q11EdgeS005G034082E0LogY ^ 2) 6 0 = q11EdgeS005G034082E0LogH6 := by
  have hBridge1 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge8 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082E0LogH5_exact : hsum (q11EdgeS005G034082E0LogY ^ 2) 5 1 = q11EdgeS005G034082E0LogH5 := by
  have hBridge1 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge8 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33942766416368124679225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4059369186413326688965689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH6)) = q11EdgeS005G034082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082E0LogY ^ 2) 5 0 q11EdgeS005G034082E0LogH6 q11EdgeS005G034082E0LogH5 q11EdgeS005G034082E0LogH6_exact hBridge32
theorem q11EdgeS005G034082E0LogH4_exact : hsum (q11EdgeS005G034082E0LogY ^ 2) 4 2 = q11EdgeS005G034082E0LogH4 := by
  have hBridge1 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge8 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E0LogH4 = N3.frac (4995393994254878522303956) (44653061050546593578622579) := by simp only [q11EdgeS005G034082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44653061050546593578622579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33942766416368124679225 : Int) * (1 : Int) * (44653061050546593578622579 : Int) = (33942766416368124679225 : Int) * 4059369186413326688965689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH5) = N3.frac (33942766416368124679225) (44653061050546593578622579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44653061050546593578622579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (44653061050546593578622579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44653061050546593578622579 + (33942766416368124679225 : Int) * 9) * (44653061050546593578622579 : Int) = (4995393994254878522303956 : Int) * 9 * 44653061050546593578622579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH5)) = N3.frac (4995393994254878522303956) (44653061050546593578622579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44653061050546593578622579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (44653061050546593578622579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4995393994254878522303956 : Int) * 44653061050546593578622579 = (4995393994254878522303956 : Int) * 44653061050546593578622579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH5)) = q11EdgeS005G034082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082E0LogY ^ 2) 4 1 q11EdgeS005G034082E0LogH5 q11EdgeS005G034082E0LogH4 q11EdgeS005G034082E0LogH5_exact hBridge32
theorem q11EdgeS005G034082E0LogH3_exact : hsum (q11EdgeS005G034082E0LogY ^ 2) 3 3 = q11EdgeS005G034082E0LogH3 := by
  have hBridge1 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge8 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E0LogH3 = N3.frac (182450162548154982914770451455993714859107951290631) (1268842820753353526145718116519782851105043681843517) := by simp only [q11EdgeS005G034082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082E0LogH4 = N3.frac (4995393994254878522303956) (44653061050546593578622579) := by simp only [q11EdgeS005G034082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (44653061050546593578622579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (181263260107621932306531159502826121586434811691931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33942766416368124679225 : Int) * (4995393994254878522303956 : Int) * (181263260107621932306531159502826121586434811691931 : Int) = (169557491504721515462755993309656181810448514100 : Int) * 4059369186413326688965689 * 44653061050546593578622579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH4) = N3.frac (169557491504721515462755993309656181810448514100) (181263260107621932306531159502826121586434811691931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (181263260107621932306531159502826121586434811691931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1268842820753353526145718116519782851105043681843517 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 181263260107621932306531159502826121586434811691931 + (169557491504721515462755993309656181810448514100 : Int) * 7) * (1268842820753353526145718116519782851105043681843517 : Int) = (182450162548154982914770451455993714859107951290631 : Int) * 7 * 181263260107621932306531159502826121586434811691931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH4)) = N3.frac (182450162548154982914770451455993714859107951290631) (1268842820753353526145718116519782851105043681843517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1268842820753353526145718116519782851105043681843517 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1268842820753353526145718116519782851105043681843517 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (182450162548154982914770451455993714859107951290631 : Int) * 1268842820753353526145718116519782851105043681843517 = (182450162548154982914770451455993714859107951290631 : Int) * 1268842820753353526145718116519782851105043681843517 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH4)) = q11EdgeS005G034082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082E0LogY ^ 2) 3 2 q11EdgeS005G034082E0LogH4 q11EdgeS005G034082E0LogH3 q11EdgeS005G034082E0LogH4_exact hBridge32
theorem q11EdgeS005G034082E0LogH2_exact : hsum (q11EdgeS005G034082E0LogY ^ 2) 2 4 = q11EdgeS005G034082E0LogH2 := by
  have hBridge1 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge8 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E0LogH2 = N3.frac (5181665765217933313842267865286434087952810464116239605444082176265594293088) (25753507244839656060601211503138901764899463429049390052398235719787400441065) := by simp only [q11EdgeS005G034082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082E0LogH3 = N3.frac (182450162548154982914770451455993714859107951290631) (1268842820753353526145718116519782851105043681843517) := by simp only [q11EdgeS005G034082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1268842820753353526145718116519782851105043681843517 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5150701448967931212120242300627780352979892685809878010479647143957480088213 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33942766416368124679225 : Int) * (182450162548154982914770451455993714859107951290631 : Int) * (5150701448967931212120242300627780352979892685809878010479647143957480088213 : Int) = (6192863250000420344405112931730746994583555661272318992887006461622840975 : Int) * 4059369186413326688965689 * 1268842820753353526145718116519782851105043681843517 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH3) = N3.frac (6192863250000420344405112931730746994583555661272318992887006461622840975) (5150701448967931212120242300627780352979892685809878010479647143957480088213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5150701448967931212120242300627780352979892685809878010479647143957480088213 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25753507244839656060601211503138901764899463429049390052398235719787400441065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5150701448967931212120242300627780352979892685809878010479647143957480088213 + (6192863250000420344405112931730746994583555661272318992887006461622840975 : Int) * 5) * (25753507244839656060601211503138901764899463429049390052398235719787400441065 : Int) = (5181665765217933313842267865286434087952810464116239605444082176265594293088 : Int) * 5 * 5150701448967931212120242300627780352979892685809878010479647143957480088213 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH3)) = N3.frac (5181665765217933313842267865286434087952810464116239605444082176265594293088) (25753507244839656060601211503138901764899463429049390052398235719787400441065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25753507244839656060601211503138901764899463429049390052398235719787400441065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25753507244839656060601211503138901764899463429049390052398235719787400441065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5181665765217933313842267865286434087952810464116239605444082176265594293088 : Int) * 25753507244839656060601211503138901764899463429049390052398235719787400441065 = (5181665765217933313842267865286434087952810464116239605444082176265594293088 : Int) * 25753507244839656060601211503138901764899463429049390052398235719787400441065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH3)) = q11EdgeS005G034082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082E0LogY ^ 2) 2 3 q11EdgeS005G034082E0LogH3 q11EdgeS005G034082E0LogH2 q11EdgeS005G034082E0LogH3_exact hBridge32
theorem q11EdgeS005G034082E0LogH1_exact : hsum (q11EdgeS005G034082E0LogY ^ 2) 1 5 = q11EdgeS005G034082E0LogH1 := by
  have hBridge1 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge8 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E0LogH1 = N3.frac (7004708930928261354837814679927178453538205163689447562874478552786117835177536998863425041277047279) (20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757) := by simp only [q11EdgeS005G034082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082E0LogH2 = N3.frac (5181665765217933313842267865286434087952810464116239605444082176265594293088) (25753507244839656060601211503138901764899463429049390052398235719787400441065) := by simp only [q11EdgeS005G034082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25753507244839656060601211503138901764899463429049390052398235719787400441065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33942766416368124679225 : Int) * (5181665765217933313842267865286434087952810464116239605444082176265594293088 : Int) * (20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757 : Int) = (35176014143296741370736986696499202658223467855117960917783299467271869916504187828031002126939360 : Int) * 4059369186413326688965689 * 25753507244839656060601211503138901764899463429049390052398235719787400441065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH2) = N3.frac (35176014143296741370736986696499202658223467855117960917783299467271869916504187828031002126939360) (20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757 + (35176014143296741370736986696499202658223467855117960917783299467271869916504187828031002126939360 : Int) * 3) * (20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757 : Int) = (7004708930928261354837814679927178453538205163689447562874478552786117835177536998863425041277047279 : Int) * 3 * 20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH2)) = N3.frac (7004708930928261354837814679927178453538205163689447562874478552786117835177536998863425041277047279) (20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7004708930928261354837814679927178453538205163689447562874478552786117835177536998863425041277047279 : Int) * 20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757 = (7004708930928261354837814679927178453538205163689447562874478552786117835177536998863425041277047279 : Int) * 20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH2)) = q11EdgeS005G034082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082E0LogY ^ 2) 1 4 q11EdgeS005G034082E0LogH2 q11EdgeS005G034082E0LogH1 q11EdgeS005G034082E0LogH2_exact hBridge32
theorem q11EdgeS005G034082E0LogH0_exact : hsum (q11EdgeS005G034082E0LogY ^ 2) 0 6 = q11EdgeS005G034082E0LogH0 := by
  have hBridge1 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge8 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E0LogH0 = N3.frac (85113480697327990171870820448519250416973003231923626493013452853528615444896931456914030995347153636254187355304949548652348) (84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573) := by simp only [q11EdgeS005G034082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082E0LogH1 = N3.frac (7004708930928261354837814679927178453538205163689447562874478552786117835177536998863425041277047279) (20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757) := by simp only [q11EdgeS005G034082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33942766416368124679225 : Int) * (7004708930928261354837814679927178453538205163689447562874478552786117835177536998863425041277047279 : Int) * (84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573 : Int) = (237759199057145659448522094137400656569343595217564046732894315546621549123066258100726675890424141666190327477937034078775 : Int) * 4059369186413326688965689 * 20908598750354893840401233079692037752639945087502988805870085759956537895783098433106182117450323757 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH1) = N3.frac (237759199057145659448522094137400656569343595217564046732894315546621549123066258100726675890424141666190327477937034078775) (84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573 + (237759199057145659448522094137400656569343595217564046732894315546621549123066258100726675890424141666190327477937034078775 : Int) * 1) * (84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573 : Int) = (85113480697327990171870820448519250416973003231923626493013452853528615444896931456914030995347153636254187355304949548652348 : Int) * 1 * 84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH1)) = N3.frac (85113480697327990171870820448519250416973003231923626493013452853528615444896931456914030995347153636254187355304949548652348) (84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (85113480697327990171870820448519250416973003231923626493013452853528615444896931456914030995347153636254187355304949548652348 : Int) * 84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573 = (85113480697327990171870820448519250416973003231923626493013452853528615444896931456914030995347153636254187355304949548652348 : Int) * 84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082E0LogY ^ 2) * q11EdgeS005G034082E0LogH1)) = q11EdgeS005G034082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082E0LogY ^ 2) 0 5 q11EdgeS005G034082E0LogH1 q11EdgeS005G034082E0LogH0 q11EdgeS005G034082E0LogH1_exact hBridge32
theorem q11EdgeS005G034082E0LogP0_exact : (q11EdgeS005G034082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082E0LogP0 := by
  have hBridge1 : q11EdgeS005G034082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082E0LogP1_exact : (q11EdgeS005G034082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082E0LogP1 := by
  have hBridge1 : q11EdgeS005G034082E0LogP1 = N3.frac (33942766416368124679225) (4059369186413326688965689) := by simp only [q11EdgeS005G034082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge10 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (33942766416368124679225 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 1 * 4059369186413326688965689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E0LogP0 * (q11EdgeS005G034082E0LogY ^ 2)) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33942766416368124679225 : Int) * 4059369186413326688965689 = (33942766416368124679225 : Int) * 4059369186413326688965689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082E0LogP0 * (q11EdgeS005G034082E0LogY ^ 2)) = q11EdgeS005G034082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E0LogY ^ 2) 0 q11EdgeS005G034082E0LogP0 q11EdgeS005G034082E0LogP1 q11EdgeS005G034082E0LogP0_exact hBridge19
theorem q11EdgeS005G034082E0LogP2_exact : (q11EdgeS005G034082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082E0LogP2 := by
  have hBridge1 : q11EdgeS005G034082E0LogP2 = N3.frac (1152111391996127825053933721594654509146600625) (16478478191601993846048287227529647416948619244721) := by simp only [q11EdgeS005G034082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082E0LogP1 = N3.frac (33942766416368124679225) (4059369186413326688965689) := by simp only [q11EdgeS005G034082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge10 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge9.trans hBridge8
  have hInt11 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16478478191601993846048287227529647416948619244721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33942766416368124679225 : Int) * (33942766416368124679225 : Int) * (16478478191601993846048287227529647416948619244721 : Int) = (1152111391996127825053933721594654509146600625 : Int) * 4059369186413326688965689 * 4059369186413326688965689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E0LogP1 * (q11EdgeS005G034082E0LogY ^ 2)) = N3.frac (1152111391996127825053933721594654509146600625) (16478478191601993846048287227529647416948619244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16478478191601993846048287227529647416948619244721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16478478191601993846048287227529647416948619244721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1152111391996127825053933721594654509146600625 : Int) * 16478478191601993846048287227529647416948619244721 = (1152111391996127825053933721594654509146600625 : Int) * 16478478191601993846048287227529647416948619244721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082E0LogP1 * (q11EdgeS005G034082E0LogY ^ 2)) = q11EdgeS005G034082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E0LogY ^ 2) 1 q11EdgeS005G034082E0LogP1 q11EdgeS005G034082E0LogP2 q11EdgeS005G034082E0LogP1_exact hBridge19
theorem q11EdgeS005G034082E0LogP3_exact : (q11EdgeS005G034082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082E0LogP3 := by
  have hBridge1 : q11EdgeS005G034082E0LogP3 = N3.frac (39105847864161299378893827702073009307770643161468902183577309515625) (66892226609973132624938211696464679908829775140388026110125287583863377769) := by simp only [q11EdgeS005G034082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082E0LogP2 = N3.frac (1152111391996127825053933721594654509146600625) (16478478191601993846048287227529647416948619244721) := by simp only [q11EdgeS005G034082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge10 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge9.trans hBridge8
  have hInt11 : (16478478191601993846048287227529647416948619244721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (66892226609973132624938211696464679908829775140388026110125287583863377769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1152111391996127825053933721594654509146600625 : Int) * (33942766416368124679225 : Int) * (66892226609973132624938211696464679908829775140388026110125287583863377769 : Int) = (39105847864161299378893827702073009307770643161468902183577309515625 : Int) * 16478478191601993846048287227529647416948619244721 * 4059369186413326688965689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E0LogP2 * (q11EdgeS005G034082E0LogY ^ 2)) = N3.frac (39105847864161299378893827702073009307770643161468902183577309515625) (66892226609973132624938211696464679908829775140388026110125287583863377769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66892226609973132624938211696464679908829775140388026110125287583863377769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (66892226609973132624938211696464679908829775140388026110125287583863377769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39105847864161299378893827702073009307770643161468902183577309515625 : Int) * 66892226609973132624938211696464679908829775140388026110125287583863377769 = (39105847864161299378893827702073009307770643161468902183577309515625 : Int) * 66892226609973132624938211696464679908829775140388026110125287583863377769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082E0LogP2 * (q11EdgeS005G034082E0LogY ^ 2)) = q11EdgeS005G034082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E0LogY ^ 2) 2 q11EdgeS005G034082E0LogP2 q11EdgeS005G034082E0LogP3 q11EdgeS005G034082E0LogP2_exact hBridge19
theorem q11EdgeS005G034082E0LogP4_exact : (q11EdgeS005G034082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082E0LogP4 := by
  have hBridge1 : q11EdgeS005G034082E0LogP4 = N3.frac (1327360659567255310265655103863128675970010839950780225578804647662735776378427993250390625) (271540243511102517407808221814182308475843442694844010465845269609825167477702577053327040486367841) := by simp only [q11EdgeS005G034082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082E0LogP3 = N3.frac (39105847864161299378893827702073009307770643161468902183577309515625) (66892226609973132624938211696464679908829775140388026110125287583863377769) := by simp only [q11EdgeS005G034082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge10 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge9.trans hBridge8
  have hInt11 : (66892226609973132624938211696464679908829775140388026110125287583863377769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (271540243511102517407808221814182308475843442694844010465845269609825167477702577053327040486367841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39105847864161299378893827702073009307770643161468902183577309515625 : Int) * (33942766416368124679225 : Int) * (271540243511102517407808221814182308475843442694844010465845269609825167477702577053327040486367841 : Int) = (1327360659567255310265655103863128675970010839950780225578804647662735776378427993250390625 : Int) * 66892226609973132624938211696464679908829775140388026110125287583863377769 * 4059369186413326688965689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E0LogP3 * (q11EdgeS005G034082E0LogY ^ 2)) = N3.frac (1327360659567255310265655103863128675970010839950780225578804647662735776378427993250390625) (271540243511102517407808221814182308475843442694844010465845269609825167477702577053327040486367841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (271540243511102517407808221814182308475843442694844010465845269609825167477702577053327040486367841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (271540243511102517407808221814182308475843442694844010465845269609825167477702577053327040486367841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1327360659567255310265655103863128675970010839950780225578804647662735776378427993250390625 : Int) * 271540243511102517407808221814182308475843442694844010465845269609825167477702577053327040486367841 = (1327360659567255310265655103863128675970010839950780225578804647662735776378427993250390625 : Int) * 271540243511102517407808221814182308475843442694844010465845269609825167477702577053327040486367841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082E0LogP3 * (q11EdgeS005G034082E0LogY ^ 2)) = q11EdgeS005G034082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E0LogY ^ 2) 3 q11EdgeS005G034082E0LogP3 q11EdgeS005G034082E0LogP4 q11EdgeS005G034082E0LogP3_exact hBridge19
theorem q11EdgeS005G034082E0LogP5_exact : (q11EdgeS005G034082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082E0LogP5 := by
  have hBridge1 : q11EdgeS005G034082E0LogP5 = N3.frac (45054292817967676855601818386049618018045528463583653339949808341441091406019175549838873722356310513934072265625) (1102282097380140837823666212394569477407839735541637174627020240753012907737322924659913043109827655773870091270480682007449) := by simp only [q11EdgeS005G034082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082E0LogP4 = N3.frac (1327360659567255310265655103863128675970010839950780225578804647662735776378427993250390625) (271540243511102517407808221814182308475843442694844010465845269609825167477702577053327040486367841) := by simp only [q11EdgeS005G034082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge10 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge9.trans hBridge8
  have hInt11 : (271540243511102517407808221814182308475843442694844010465845269609825167477702577053327040486367841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1102282097380140837823666212394569477407839735541637174627020240753012907737322924659913043109827655773870091270480682007449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1327360659567255310265655103863128675970010839950780225578804647662735776378427993250390625 : Int) * (33942766416368124679225 : Int) * (1102282097380140837823666212394569477407839735541637174627020240753012907737322924659913043109827655773870091270480682007449 : Int) = (45054292817967676855601818386049618018045528463583653339949808341441091406019175549838873722356310513934072265625 : Int) * 271540243511102517407808221814182308475843442694844010465845269609825167477702577053327040486367841 * 4059369186413326688965689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E0LogP4 * (q11EdgeS005G034082E0LogY ^ 2)) = N3.frac (45054292817967676855601818386049618018045528463583653339949808341441091406019175549838873722356310513934072265625) (1102282097380140837823666212394569477407839735541637174627020240753012907737322924659913043109827655773870091270480682007449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1102282097380140837823666212394569477407839735541637174627020240753012907737322924659913043109827655773870091270480682007449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1102282097380140837823666212394569477407839735541637174627020240753012907737322924659913043109827655773870091270480682007449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45054292817967676855601818386049618018045528463583653339949808341441091406019175549838873722356310513934072265625 : Int) * 1102282097380140837823666212394569477407839735541637174627020240753012907737322924659913043109827655773870091270480682007449 = (45054292817967676855601818386049618018045528463583653339949808341441091406019175549838873722356310513934072265625 : Int) * 1102282097380140837823666212394569477407839735541637174627020240753012907737322924659913043109827655773870091270480682007449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082E0LogP4 * (q11EdgeS005G034082E0LogY ^ 2)) = q11EdgeS005G034082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E0LogY ^ 2) 4 q11EdgeS005G034082E0LogP4 q11EdgeS005G034082E0LogP5 q11EdgeS005G034082E0LogP4_exact hBridge19
theorem q11EdgeS005G034082E0LogP6_exact : (q11EdgeS005G034082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082E0LogP6 := by
  have hBridge1 : q11EdgeS005G034082E0LogP6 = N3.frac (1529267337174928860439185454941423173410235468340526098020936925177225961491907123153153970427944083287506826654869756495581172119140625) (4474569980839997655017902709951978519449158129548083593867747134172814007276947662944704076935627021887556284369901032793001420097533305826003417361) := by simp only [q11EdgeS005G034082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082E0LogP5 = N3.frac (45054292817967676855601818386049618018045528463583653339949808341441091406019175549838873722356310513934072265625) (1102282097380140837823666212394569477407839735541637174627020240753012907737322924659913043109827655773870091270480682007449) := by simp only [q11EdgeS005G034082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge10 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge9.trans hBridge8
  have hInt11 : (1102282097380140837823666212394569477407839735541637174627020240753012907737322924659913043109827655773870091270480682007449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4474569980839997655017902709951978519449158129548083593867747134172814007276947662944704076935627021887556284369901032793001420097533305826003417361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45054292817967676855601818386049618018045528463583653339949808341441091406019175549838873722356310513934072265625 : Int) * (33942766416368124679225 : Int) * (4474569980839997655017902709951978519449158129548083593867747134172814007276947662944704076935627021887556284369901032793001420097533305826003417361 : Int) = (1529267337174928860439185454941423173410235468340526098020936925177225961491907123153153970427944083287506826654869756495581172119140625 : Int) * 1102282097380140837823666212394569477407839735541637174627020240753012907737322924659913043109827655773870091270480682007449 * 4059369186413326688965689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E0LogP5 * (q11EdgeS005G034082E0LogY ^ 2)) = N3.frac (1529267337174928860439185454941423173410235468340526098020936925177225961491907123153153970427944083287506826654869756495581172119140625) (4474569980839997655017902709951978519449158129548083593867747134172814007276947662944704076935627021887556284369901032793001420097533305826003417361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4474569980839997655017902709951978519449158129548083593867747134172814007276947662944704076935627021887556284369901032793001420097533305826003417361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4474569980839997655017902709951978519449158129548083593867747134172814007276947662944704076935627021887556284369901032793001420097533305826003417361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1529267337174928860439185454941423173410235468340526098020936925177225961491907123153153970427944083287506826654869756495581172119140625 : Int) * 4474569980839997655017902709951978519449158129548083593867747134172814007276947662944704076935627021887556284369901032793001420097533305826003417361 = (1529267337174928860439185454941423173410235468340526098020936925177225961491907123153153970427944083287506826654869756495581172119140625 : Int) * 4474569980839997655017902709951978519449158129548083593867747134172814007276947662944704076935627021887556284369901032793001420097533305826003417361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082E0LogP5 * (q11EdgeS005G034082E0LogY ^ 2)) = q11EdgeS005G034082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E0LogY ^ 2) 5 q11EdgeS005G034082E0LogP5 q11EdgeS005G034082E0LogP6 q11EdgeS005G034082E0LogP5_exact hBridge19
def q11EdgeS005G034082E0LogPositive : QI := ⟨((-2488015887517 : Rat) / 1099511627776), ((-1244007943757 : Rat) / 549755813888)⟩
theorem q11EdgeS005G034082E0LogPositive_exact : logPos q11EdgeS005G034082E0LogArgument q11EdgeS005G034082E0LogK = q11EdgeS005G034082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082E0LogArgument q11EdgeS005G034082E0LogK q11EdgeS005G034082E0LogDown q11EdgeS005G034082E0LogUp q11EdgeS005G034082E0LogY q11EdgeS005G034082E0LogH0 q11EdgeS005G034082E0LogP6 q11EdgeS005G034082E0LogPositive
    q11EdgeS005G034082E0LogDown_exact q11EdgeS005G034082E0LogUp_exact q11EdgeS005G034082E0LogY_exact q11EdgeS005G034082E0LogH0_exact q11EdgeS005G034082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082E0LogDown = N3.frac (915276000341) (1099511627776) := by simp only [q11EdgeS005G034082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082E0LogUp = N3.frac (457638000171) (549755813888) := by simp only [q11EdgeS005G034082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082E0LogY = N3.frac (-184235627435) (2014787628117) := by simp only [q11EdgeS005G034082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082E0LogH0 = N3.frac (85113480697327990171870820448519250416973003231923626493013452853528615444896931456914030995347153636254187355304949548652348) (84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573) := by simp only [q11EdgeS005G034082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082E0LogP6 = N3.frac (1529267337174928860439185454941423173410235468340526098020936925177225961491907123153153970427944083287506826654869756495581172119140625) (4474569980839997655017902709951978519449158129548083593867747134172814007276947662944704076935627021887556284369901032793001420097533305826003417361) := by simp only [q11EdgeS005G034082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (915276000341 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2014787628117 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-184235627435 : Int) * 1 < (0 : Int) * 2014787628117 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G034082E0LogY) = N3.frac (184235627435) (2014787628117) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-184235627435) (2014787628117))
  have hInt18 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-184235627435 : Int) * (85113480697327990171870820448519250416973003231923626493013452853528615444896931456914030995347153636254187355304949548652348 : Int) * (171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041 : Int) = (-15680935519448983597302134093101172217246906623889732148940922130365635620217417835870745169282820415816631970550650655856985392465967380 : Int) * 2014787628117 * 84875721498270844512422298354381849760403659636706062446280558537981993895773865198813304319456729494587997027827012514573573 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogH0) = N3.frac (-15680935519448983597302134093101172217246906623889732148940922130365635620217417835870745169282820415816631970550650655856985392465967380) (171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-15680935519448983597302134093101172217246906623889732148940922130365635620217417835870745169282820415816631970550650655856985392465967380 : Int) * (171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041 : Int) = (-31361871038897967194604268186202344434493813247779464297881844260731271240434835671741490338565640831633263941101301311713970784931934760 : Int) * 1 * 171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogH0)) = N3.frac (-31361871038897967194604268186202344434493813247779464297881844260731271240434835671741490338565640831633263941101301311713970784931934760) (171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4474569980839997655017902709951978519449158129548083593867747134172814007276947662944704076935627021887556284369901032793001420097533305826003417361 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9015308238540149010637362224156013412172302661204651557191639374646368090504915359755906698895591853123001970462970461727039967035721824047583402766305609539237 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (184235627435 : Int) * (1529267337174928860439185454941423173410235468340526098020936925177225961491907123153153970427944083287506826654869756495581172119140625 : Int) * (9015308238540149010637362224156013412172302661204651557191639374646368090504915359755906698895591853123001970462970461727039967035721824047583402766305609539237 : Int) = (281745527380274718954502881951459019525083540160807903906879626176585873588232657508867137340953713641569717705605711786169064050342601619873046875 : Int) * 2014787628117 * 4474569980839997655017902709951978519449158129548083593867747134172814007276947662944704076935627021887556284369901032793001420097533305826003417361 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G034082E0LogY) * q11EdgeS005G034082E0LogP6) = N3.frac (281745527380274718954502881951459019525083540160807903906879626176585873588232657508867137340953713641569717705605711786169064050342601619873046875) (9015308238540149010637362224156013412172302661204651557191639374646368090504915359755906698895591853123001970462970461727039967035721824047583402766305609539237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2014787628117 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-184235627435 : Int) * (-184235627435 : Int) * (4059369186413326688965689 : Int) = (33942766416368124679225 : Int) * 2014787628117 * 2014787628117 := by decide +kernel
  have hBridge37 : (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) = N3.frac (33942766416368124679225) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G034082E0LogY ^ 2) = (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogY) := pow_two q11EdgeS005G034082E0LogY
  have hBridge39 : (q11EdgeS005G034082E0LogY ^ 2) = N3.frac (33942766416368124679225) (4059369186413326688965689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4059369186413326688965689 - (33942766416368124679225 : Int) * 1) * (4059369186413326688965689 : Int) = (4025426419996958564286464 : Int) * 1 * 4059369186413326688965689 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G034082E0LogY ^ 2)) = N3.frac (4025426419996958564286464) (4059369186413326688965689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9015308238540149010637362224156013412172302661204651557191639374646368090504915359755906698895591853123001970462970461727039967035721824047583402766305609539237 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4059369186413326688965689 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (8939925959259781547095778491897483121834825180070724564696447478363466240686649738309378477176442150393875918584851983853106474691674850285454859499037693837312 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4025426419996958564286464 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (281745527380274718954502881951459019525083540160807903906879626176585873588232657508867137340953713641569717705605711786169064050342601619873046875 : Int) * 4059369186413326688965689 * (8939925959259781547095778491897483121834825180070724564696447478363466240686649738309378477176442150393875918584851983853106474691674850285454859499037693837312 : Int) = (281745527380274718954502881951459019525083540160807903906879626176585873588232657508867137340953713641569717705605711786169064050342601619873046875 : Int) * 9015308238540149010637362224156013412172302661204651557191639374646368090504915359755906698895591853123001970462970461727039967035721824047583402766305609539237 * (4025426419996958564286464 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G034082E0LogY) * q11EdgeS005G034082E0LogP6) / ((1 : Rat) - (q11EdgeS005G034082E0LogY ^ 2))) = N3.frac (281745527380274718954502881951459019525083540160807903906879626176585873588232657508867137340953713641569717705605711786169064050342601619873046875) (8939925959259781547095778491897483121834825180070724564696447478363466240686649738309378477176442150393875918584851983853106474691674850285454859499037693837312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8939925959259781547095778491897483121834825180070724564696447478363466240686649738309378477176442150393875918584851983853106474691674850285454859499037693837312 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4469962979629890773547889245948741560917412590035362282348223739181733120343324869154689238588221075196937959292425991926553237345837425142727429749518846918656 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (281745527380274718954502881951459019525083540160807903906879626176585873588232657508867137340953713641569717705605711786169064050342601619873046875 : Int) * (4469962979629890773547889245948741560917412590035362282348223739181733120343324869154689238588221075196937959292425991926553237345837425142727429749518846918656 : Int) = (281745527380274718954502881951459019525083540160807903906879626176585873588232657508867137340953713641569717705605711786169064050342601619873046875 : Int) * 1 * 8939925959259781547095778491897483121834825180070724564696447478363466240686649738309378477176442150393875918584851983853106474691674850285454859499037693837312 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G034082E0LogY) * q11EdgeS005G034082E0LogP6) / ((1 : Rat) - (q11EdgeS005G034082E0LogY ^ 2)))) = N3.frac (281745527380274718954502881951459019525083540160807903906879626176585873588232657508867137340953713641569717705605711786169064050342601619873046875) (4469962979629890773547889245948741560917412590035362282348223739181733120343324869154689238588221075196937959292425991926553237345837425142727429749518846918656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge61 : (q11EdgeS005G034082E0LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS005G034082E0LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G034082E0LogK : Rat) = N3.frac (-3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-3 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G034082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((457638000171 : Int) * 1099511627776 - (915276000341 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G034082E0LogUp - q11EdgeS005G034082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (915276000341 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (915276000341 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (915276000341 : Int) = (1 : Int) * 1099511627776 * (915276000341 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082E0LogUp - q11EdgeS005G034082E0LogDown) / q11EdgeS005G034082E0LogDown) = N3.frac (1) (915276000341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4469962979629890773547889245948741560917412590035362282348223739181733120343324869154689238588221075196937959292425991926553237345837425142727429749518846918656 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (344187149431501589563187471938053100190640769432722895740813227916993450266436014924911071371293022790164222865516801378344599275629481735990012090712951212736512 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-31361871038897967194604268186202344434493813247779464297881844260731271240434835671741490338565640831633263941101301311713970784931934760 : Int) * 4469962979629890773547889245948741560917412590035362282348223739181733120343324869154689238588221075196937959292425991926553237345837425142727429749518846918656 - (281745527380274718954502881951459019525083540160807903906879626176585873588232657508867137340953713641569717705605711786169064050342601619873046875 : Int) * 171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041) * (344187149431501589563187471938053100190640769432722895740813227916993450266436014924911071371293022790164222865516801378344599275629481735990012090712951212736512 : Int) = (-63122452130280364263024425127878884521895913215604562027009426339055145564805598592774465084023523530749103925600886160262880352277783603497351321827743424153695 : Int) * 171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041 * 4469962979629890773547889245948741560917412590035362282348223739181733120343324869154689238588221075196937959292425991926553237345837425142727429749518846918656 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082E0LogY) * q11EdgeS005G034082E0LogP6) / ((1 : Rat) - (q11EdgeS005G034082E0LogY ^ 2))))) = N3.frac (-63122452130280364263024425127878884521895913215604562027009426339055145564805598592774465084023523530749103925600886160262880352277783603497351321827743424153695) (344187149431501589563187471938053100190640769432722895740813227916993450266436014924911071371293022790164222865516801378344599275629481735990012090712951212736512) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G034082E0LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (344187149431501589563187471938053100190640769432722895740813227916993450266436014924911071371293022790164222865516801378344599275629481735990012090712951212736512 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (164121222224951548368066535920168447585411438671456764097601522406098103650300986731009994207045089144785033638723755540058421743216267459864622159344173056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-63122452130280364263024425127878884521895913215604562027009426339055145564805598592774465084023523530749103925600886160262880352277783603497351321827743424153695 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 344187149431501589563187471938053100190640769432722895740813227916993450266436014924911071371293022790164222865516801378344599275629481735990012090712951212736512) * (164121222224951548368066535920168447585411438671456764097601522406098103650300986731009994207045089144785033638723755540058421743216267459864622159344173056000000000000000000000 : Int) = (-371379618058447882573657794082834412142839076202325004588422956667264389833231675705361964440860551032152629852735257574423715768575708461785794229747878890984939947421805221099 : Int) * 344187149431501589563187471938053100190640769432722895740813227916993450266436014924911071371293022790164222865516801378344599275629481735990012090712951212736512 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082E0LogY) * q11EdgeS005G034082E0LogP6) / ((1 : Rat) - (q11EdgeS005G034082E0LogY ^ 2))))) + ((q11EdgeS005G034082E0LogK : Rat) * L2.hi)) = N3.frac (-371379618058447882573657794082834412142839076202325004588422956667264389833231675705361964440860551032152629852735257574423715768575708461785794229747878890984939947421805221099) (164121222224951548368066535920168447585411438671456764097601522406098103650300986731009994207045089144785033638723755540058421743216267459864622159344173056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4469962979629890773547889245948741560917412590035362282348223739181733120343324869154689238588221075196937959292425991926553237345837425142727429749518846918656 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (114729049810500529854395823979351033396880256477574298580271075972331150088812004974970357123764340930054740955172267126114866425209827245330004030237650404245504 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-31361871038897967194604268186202344434493813247779464297881844260731271240434835671741490338565640831633263941101301311713970784931934760 : Int) * 4469962979629890773547889245948741560917412590035362282348223739181733120343324869154689238588221075196937959292425991926553237345837425142727429749518846918656 + (281745527380274718954502881951459019525083540160807903906879626176585873588232657508867137340953713641569717705605711786169064050342601619873046875 : Int) * 171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041) * (114729049810500529854395823979351033396880256477574298580271075972331150088812004974970357123764340930054740955172267126114866425209827245330004030237650404245504 : Int) = (-21040817376745658483935954273719963692691796175532566387274887307284495367458134789413959084922385997199532351233361474578739024220904522544532853726094324978315 : Int) * 171006553602220180332037827843686719392478734143925577466856093265470714736920598374114348052901534872415026719833432190819765040359952041 * 4469962979629890773547889245948741560917412590035362282348223739181733120343324869154689238588221075196937959292425991926553237345837425142727429749518846918656 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082E0LogY) * q11EdgeS005G034082E0LogP6) / ((1 : Rat) - (q11EdgeS005G034082E0LogY ^ 2))))) = N3.frac (-21040817376745658483935954273719963692691796175532566387274887307284495367458134789413959084922385997199532351233361474578739024220904522544532853726094324978315) (114729049810500529854395823979351033396880256477574298580271075972331150088812004974970357123764340930054740955172267126114866425209827245330004030237650404245504) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (114729049810500529854395823979351033396880256477574298580271075972331150088812004974970357123764340930054740955172267126114866425209827245330004030237650404245504 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (915276000341 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (114729049810500529854395823979351033396880256477574298580271075972331150088812004974970357123764340930054740955172267126114866425209827245330004030237650404245504 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-21040817376745658483935954273719963692691796175532566387274887307284495367458134789413959084922385997199532351233361474578739024220904522544532853726094324978315 : Int) * 915276000341 + (1 : Int) * 114729049810500529854395823979351033396880256477574298580271075972331150088812004974970357123764340930054740955172267126114866425209827245330004030237650404245504) * (114729049810500529854395823979351033396880256477574298580271075972331150088812004974970357123764340930054740955172267126114866425209827245330004030237650404245504 : Int) = (-21040817376620309354528260335797006911188050014916421294748186266255706214261160271510459272439728393299530496055082891572761296933095750742292834255720189317771 : Int) * 114729049810500529854395823979351033396880256477574298580271075972331150088812004974970357123764340930054740955172267126114866425209827245330004030237650404245504 * 915276000341 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082E0LogY) * q11EdgeS005G034082E0LogP6) / ((1 : Rat) - (q11EdgeS005G034082E0LogY ^ 2))))) + ((q11EdgeS005G034082E0LogUp - q11EdgeS005G034082E0LogDown) / q11EdgeS005G034082E0LogDown)) = N3.frac (-21040817376620309354528260335797006911188050014916421294748186266255706214261160271510459272439728393299530496055082891572761296933095750742292834255720189317771) (114729049810500529854395823979351033396880256477574298580271075972331150088812004974970357123764340930054740955172267126114866425209827245330004030237650404245504) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G034082E0LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (114729049810500529854395823979351033396880256477574298580271075972331150088812004974970357123764340930054740955172267126114866425209827245330004030237650404245504 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (54707074074983849456022178640056149195137146223818921365867174135366034550100328910336664735681696381595011212907918513352807247738755819954874053114724352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-21040817376620309354528260335797006911188050014916421294748186266255706214261160271510459272439728393299530496055082891572761296933095750742292834255720189317771 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 114729049810500529854395823979351033396880256477574298580271075972331150088812004974970357123764340930054740955172267126114866425209827245330004030237650404245504) * (54707074074983849456022178640056149195137146223818921365867174135366034550100328910336664735681696381595011212907918513352807247738755819954874053114724352000000000000000000000 : Int) = (-123793206019415959935925703781067845747813849250346633685316020738614504187631117138363073163600912081806771969695716593869965114820009453558205814936439579419850785627904702727 : Int) * 114729049810500529854395823979351033396880256477574298580271075972331150088812004974970357123764340930054740955172267126114866425209827245330004030237650404245504 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082E0LogY) * q11EdgeS005G034082E0LogP6) / ((1 : Rat) - (q11EdgeS005G034082E0LogY ^ 2))))) + ((q11EdgeS005G034082E0LogUp - q11EdgeS005G034082E0LogDown) / q11EdgeS005G034082E0LogDown)) + ((q11EdgeS005G034082E0LogK : Rat) * L2.lo)) = N3.frac (-123793206019415959935925703781067845747813849250346633685316020738614504187631117138363073163600912081806771969695716593869965114820009453558205814936439579419850785627904702727) (54707074074983849456022178640056149195137146223818921365867174135366034550100328910336664735681696381595011212907918513352807247738755819954874053114724352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (164121222224951548368066535920168447585411438671456764097601522406098103650300986731009994207045089144785033638723755540058421743216267459864622159344173056000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-2488015887517 : Int) * 164121222224951548368066535920168447585411438671456764097601522406098103650300986731009994207045089144785033638723755540058421743216267459864622159344173056000000000000000000000 ≤ (-371379618058447882573657794082834412142839076202325004588422956667264389833231675705361964440860551032152629852735257574423715768575708461785794229747878890984939947421805221099 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-371379618058447882573657794082834412142839076202325004588422956667264389833231675705361964440860551032152629852735257574423715768575708461785794229747878890984939947421805221099 : Int) * 1099511627776 < ((-2488015887517 : Int)+1) * 164121222224951548368066535920168447585411438671456764097601522406098103650300986731009994207045089144785033638723755540058421743216267459864622159344173056000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082E0LogY) * q11EdgeS005G034082E0LogP6) / ((1 : Rat) - (q11EdgeS005G034082E0LogY ^ 2))))) + ((q11EdgeS005G034082E0LogK : Rat) * L2.hi))) = N3.frac (-2488015887517) 1099511627776 := root129_rdn_cert (-2488015887517 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (54707074074983849456022178640056149195137146223818921365867174135366034550100328910336664735681696381595011212907918513352807247738755819954874053114724352000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-2488015887514 : Int)-1) * 54707074074983849456022178640056149195137146223818921365867174135366034550100328910336664735681696381595011212907918513352807247738755819954874053114724352000000000000000000000 < (-123793206019415959935925703781067845747813849250346633685316020738614504187631117138363073163600912081806771969695716593869965114820009453558205814936439579419850785627904702727 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-123793206019415959935925703781067845747813849250346633685316020738614504187631117138363073163600912081806771969695716593869965114820009453558205814936439579419850785627904702727 : Int) * 1099511627776 ≤ (-2488015887514 : Int) * 54707074074983849456022178640056149195137146223818921365867174135366034550100328910336664735681696381595011212907918513352807247738755819954874053114724352000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082E0LogY) * q11EdgeS005G034082E0LogP6) / ((1 : Rat) - (q11EdgeS005G034082E0LogY ^ 2))))) + ((q11EdgeS005G034082E0LogUp - q11EdgeS005G034082E0LogDown) / q11EdgeS005G034082E0LogDown)) + ((q11EdgeS005G034082E0LogK : Rat) * L2.lo))) = N3.frac (-2488015887514) 1099511627776 := root129_rup_cert (-2488015887514 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G034082E0LogPositive.lo = N3.frac (-2488015887517) (1099511627776) := by simp only [q11EdgeS005G034082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G034082E0LogPositive.hi = N3.frac (-1244007943757) (549755813888) := by simp only [q11EdgeS005G034082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-2488015887517 : Int) * 1099511627776 = (-2488015887517 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082E0LogY) * q11EdgeS005G034082E0LogP6) / ((1 : Rat) - (q11EdgeS005G034082E0LogY ^ 2))))) + ((q11EdgeS005G034082E0LogK : Rat) * L2.hi))) = q11EdgeS005G034082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-2488015887514 : Int) * 549755813888 = (-1244007943757 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G034082E0LogY * q11EdgeS005G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082E0LogY) * q11EdgeS005G034082E0LogP6) / ((1 : Rat) - (q11EdgeS005G034082E0LogY ^ 2))))) + ((q11EdgeS005G034082E0LogUp - q11EdgeS005G034082E0LogDown) / q11EdgeS005G034082E0LogDown)) + ((q11EdgeS005G034082E0LogK : Rat) * L2.lo))) = q11EdgeS005G034082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G034082E0LogValue : QI := ⟨((-2488015887517 : Rat) / 1099511627776), ((-1244007943757 : Rat) / 549755813888)⟩
theorem q11EdgeS005G034082E0LogValue_exact : logI q11EdgeS005G034082E0LogArgument = q11EdgeS005G034082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082E0LogArgument q11EdgeS005G034082E0LogK q11EdgeS005G034082E0LogPositive q11EdgeS005G034082E0LogValue q11EdgeS005G034082E0LogK_exact q11EdgeS005G034082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082E0LogArgument = N3.frac (7929960580617464212645608264989262138822108161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 76209439451589562229298702971681882604025000000 < (7929960580617464212645608264989262138822108161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082E0LogPositive.lo = N3.frac (-2488015887517) (1099511627776) := by simp only [q11EdgeS005G034082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082E0LogPositive.hi = N3.frac (-1244007943757) (549755813888) := by simp only [q11EdgeS005G034082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082E0LogValue.lo = N3.frac (-2488015887517) (1099511627776) := by simp only [q11EdgeS005G034082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082E0LogValue.hi = N3.frac (-1244007943757) (549755813888) := by simp only [q11EdgeS005G034082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-2488015887517 : Int) * 1099511627776 = (-2488015887517 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082E0LogPositive.lo = q11EdgeS005G034082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1244007943757 : Int) * 549755813888 = (-1244007943757 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082E0LogPositive.hi = q11EdgeS005G034082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082E0AtanMagnitude : Rat := ((28681297924906899205631 : Rat) / 84305063489450000000000)
def q11EdgeS005G034082E0AtanReduced : Rat := ((28681297924906899205631 : Rat) / 84305063489450000000000)
def q11EdgeS005G034082E0AtanRatio : Rat := ((30420128210177596822524 : Rat) / 365901551882706899205631)
def q11EdgeS005G034082E0AtanDown : Rat := ((22852652929 : Rat) / 274877906944)
def q11EdgeS005G034082E0AtanUp : Rat := ((91410611717 : Rat) / 1099511627776)
def q11EdgeS005G034082E0AtanIndex : Nat := 1
theorem q11EdgeS005G034082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082E0AtanArgument = q11EdgeS005G034082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082E0AtanArgument = N3.frac (-28681297924906899205631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-28681297924906899205631 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G034082E0AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G034082E0AtanArgument) = N3.frac (28681297924906899205631) (84305063489450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-28681297924906899205631) (84305063489450000000000))
  have hBridge8 : q11EdgeS005G034082E0AtanMagnitude = N3.frac (28681297924906899205631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28681297924906899205631 : Int) * 84305063489450000000000 = (28681297924906899205631 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G034082E0AtanArgument) = q11EdgeS005G034082E0AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G034082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082E0AtanMagnitude = q11EdgeS005G034082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G034082E0AtanMagnitude = N3.frac (28681297924906899205631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (28681297924906899205631 : Int) * 1 ≤ (1 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G034082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G034082E0AtanReduced = N3.frac (28681297924906899205631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (28681297924906899205631 : Int) * 84305063489450000000000 = (28681297924906899205631 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G034082E0AtanMagnitude = q11EdgeS005G034082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G034082E0AtanIndex_exact : atIdx q11EdgeS005G034082E0AtanReduced = q11EdgeS005G034082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G034082E0AtanReduced = N3.frac (28681297924906899205631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 84305063489450000000000 ≤ (28681297924906899205631 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (28681297924906899205631 : Int) * 8 < (3 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G034082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G034082E0AtanIndex]
theorem q11EdgeS005G034082E0AtanRatio_exact : (q11EdgeS005G034082E0AtanReduced - (q11EdgeS005G034082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082E0AtanReduced * ((q11EdgeS005G034082E0AtanIndex : Rat) / 4)) = q11EdgeS005G034082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G034082E0AtanReduced = N3.frac (28681297924906899205631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G034082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G034082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G034082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((28681297924906899205631 : Int) * 4 - (1 : Int) * 84305063489450000000000) * (84305063489450000000000 : Int) = (7605032052544399205631 : Int) * 84305063489450000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082E0AtanReduced - ((q11EdgeS005G034082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (7605032052544399205631) (84305063489450000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (337220253957800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28681297924906899205631 : Int) * (1 : Int) * (337220253957800000000000 : Int) = (28681297924906899205631 : Int) * 84305063489450000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082E0AtanReduced * ((q11EdgeS005G034082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (28681297924906899205631) (337220253957800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (337220253957800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (337220253957800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 337220253957800000000000 + (28681297924906899205631 : Int) * 1) * (337220253957800000000000 : Int) = (365901551882706899205631 : Int) * 1 * 337220253957800000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082E0AtanReduced * ((q11EdgeS005G034082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (365901551882706899205631) (337220253957800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (337220253957800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (365901551882706899205631 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (365901551882706899205631 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (7605032052544399205631 : Int) * 337220253957800000000000 * (365901551882706899205631 : Int) = (30420128210177596822524 : Int) * 84305063489450000000000 * (365901551882706899205631 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082E0AtanReduced - ((q11EdgeS005G034082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082E0AtanReduced * ((q11EdgeS005G034082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30420128210177596822524) (365901551882706899205631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082E0AtanRatio = N3.frac (30420128210177596822524) (365901551882706899205631) := by simp only [q11EdgeS005G034082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (365901551882706899205631 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (365901551882706899205631 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (30420128210177596822524 : Int) * 365901551882706899205631 = (30420128210177596822524 : Int) * 365901551882706899205631 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082E0AtanReduced - ((q11EdgeS005G034082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082E0AtanReduced * ((q11EdgeS005G034082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082E0AtanDown_exact : rdn q11EdgeS005G034082E0AtanRatio = q11EdgeS005G034082E0AtanDown := by
  have hBridge1 : q11EdgeS005G034082E0AtanRatio = N3.frac (30420128210177596822524) (365901551882706899205631) := by simp only [q11EdgeS005G034082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (365901551882706899205631 : Nat) := by decide +kernel
  have hInt3 : (91410611716 : Int) * 365901551882706899205631 ≤ (30420128210177596822524 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (30420128210177596822524 : Int) * 1099511627776 < ((91410611716 : Int)+1) * 365901551882706899205631 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082E0AtanRatio) = N3.frac (91410611716) 1099511627776 := root129_rdn_cert (91410611716 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (91410611716 : Int) * 274877906944 = (22852652929 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082E0AtanRatio) = q11EdgeS005G034082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082E0AtanUp_exact : rup q11EdgeS005G034082E0AtanRatio = q11EdgeS005G034082E0AtanUp := by
  have hBridge1 : q11EdgeS005G034082E0AtanRatio = N3.frac (30420128210177596822524) (365901551882706899205631) := by simp only [q11EdgeS005G034082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (365901551882706899205631 : Nat) := by decide +kernel
  have hInt3 : ((91410611717 : Int)-1) * 365901551882706899205631 < (30420128210177596822524 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (30420128210177596822524 : Int) * 1099511627776 ≤ (91410611717 : Int) * 365901551882706899205631 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082E0AtanRatio) = N3.frac (91410611717) 1099511627776 := root129_rup_cert (91410611717 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082E0AtanUp = N3.frac (91410611717) (1099511627776) := by simp only [q11EdgeS005G034082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (91410611717 : Int) * 1099511627776 = (91410611717 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082E0AtanRatio) = q11EdgeS005G034082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082E0AtanH0 : Rat := ((8513418531343356530744628915396448529982155963317003869428924637302868895685418327856685007947744838997390006460155333 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G034082E0AtanH1 : Rat := ((37489076158935463784917653904086543105983145220824453676463423488808705766905322526909147354427 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G034082E0AtanH2 : Rat := ((297463942742109716260731880993798867663132202156250214711009849567137733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G034082E0AtanH3 : Rat := ((562168877961596172974445008503825810173067182655 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G034082E0AtanH4 : Rat := ((826436307272017567099127 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G034082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082E0AtanP1 : Rat := ((522243745893332279041 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G034082E0AtanP2 : Rat := ((272738530124699415669556257866587087879681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G034082E0AtanP3 : Rat := ((142435991621764472537170905521597829944050442585403776126065921 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G034082E0AtanP4 : Rat := ((74386305814581570658697423313996569709980723876467285774701734307819960332332661761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G034082E0AtanP5 : Rat := ((38847782991774043171561203659683424220020779688130501157708904531904618440928917655875887435715922451201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G034082E0AtanP6 : Rat := ((20288011709275359015439503838098670802409499089191185912504115738430924568932625323669790952231759985031272372528008437578241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G034082E0AtanH6_exact : hsum (-q11EdgeS005G034082E0AtanDown ^ 2) 6 0 = q11EdgeS005G034082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22852652929 : Int) * (22852652929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0AtanDown ^ 2) = (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) := pow_two q11EdgeS005G034082E0AtanDown
  have hBridge8 : (q11EdgeS005G034082E0AtanDown ^ 2) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E0AtanDown ^ 2)) = N3.frac (-522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082E0AtanH5_exact : hsum (-q11EdgeS005G034082E0AtanDown ^ 2) 5 1 = q11EdgeS005G034082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22852652929 : Int) * (22852652929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0AtanDown ^ 2) = (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) := pow_two q11EdgeS005G034082E0AtanDown
  have hBridge8 : (q11EdgeS005G034082E0AtanDown ^ 2) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E0AtanDown ^ 2)) = N3.frac (-522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-522243745893332279041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH6)) = q11EdgeS005G034082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082E0AtanDown ^ 2) 5 0 q11EdgeS005G034082E0AtanH6 q11EdgeS005G034082E0AtanH5 q11EdgeS005G034082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1efadea9ec8b86af : q11EdgeS005G034082E0AtanH4 = N3.frac (826436307272017567099127) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanH4_exact : hsum (-q11EdgeS005G034082E0AtanDown ^ 2) 4 2 = q11EdgeS005G034082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22852652929 : Int) * (22852652929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0AtanDown ^ 2) = (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) := pow_two q11EdgeS005G034082E0AtanDown
  have hBridge8 : (q11EdgeS005G034082E0AtanDown ^ 2) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E0AtanDown ^ 2)) = N3.frac (-522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E0AtanH4 = N3.frac (826436307272017567099127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1efadea9ec8b86af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-522243745893332279041 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-522243745893332279041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH5) = N3.frac (-522243745893332279041) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-522243745893332279041 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826436307272017567099127 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH5)) = N3.frac (826436307272017567099127) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826436307272017567099127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826436307272017567099127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH5)) = q11EdgeS005G034082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082E0AtanDown ^ 2) 4 1 q11EdgeS005G034082E0AtanH5 q11EdgeS005G034082E0AtanH4 q11EdgeS005G034082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1bc8e78837f314b4 : q11EdgeS005G034082E0AtanH3 = N3.frac (562168877961596172974445008503825810173067182655) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanH3_exact : hsum (-q11EdgeS005G034082E0AtanDown ^ 2) 3 3 = q11EdgeS005G034082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22852652929 : Int) * (22852652929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0AtanDown ^ 2) = (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) := pow_two q11EdgeS005G034082E0AtanDown
  have hBridge8 : (q11EdgeS005G034082E0AtanDown ^ 2) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E0AtanDown ^ 2)) = N3.frac (-522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E0AtanH3 = N3.frac (562168877961596172974445008503825810173067182655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1bc8e78837f314b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082E0AtanH4 = N3.frac (826436307272017567099127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1efadea9ec8b86af
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-522243745893332279041 : Int) * (826436307272017567099127 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-431601192851991417805176485453466262071497207 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH4) = N3.frac (-431601192851991417805176485453466262071497207) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-431601192851991417805176485453466262071497207 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562168877961596172974445008503825810173067182655 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH4)) = N3.frac (562168877961596172974445008503825810173067182655) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562168877961596172974445008503825810173067182655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562168877961596172974445008503825810173067182655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH4)) = q11EdgeS005G034082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082E0AtanDown ^ 2) 3 2 q11EdgeS005G034082E0AtanH4 q11EdgeS005G034082E0AtanH3 q11EdgeS005G034082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c90c9697e2cd7b4e : q11EdgeS005G034082E0AtanH2 = N3.frac (297463942742109716260731880993798867663132202156250214711009849567137733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanH2_exact : hsum (-q11EdgeS005G034082E0AtanDown ^ 2) 2 4 = q11EdgeS005G034082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22852652929 : Int) * (22852652929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0AtanDown ^ 2) = (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) := pow_two q11EdgeS005G034082E0AtanDown
  have hBridge8 : (q11EdgeS005G034082E0AtanDown ^ 2) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E0AtanDown ^ 2)) = N3.frac (-522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E0AtanH2 = N3.frac (297463942742109716260731880993798867663132202156250214711009849567137733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c90c9697e2cd7b4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082E0AtanH3 = N3.frac (562168877961596172974445008503825810173067182655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1bc8e78837f314b4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-522243745893332279041 : Int) * (562168877961596172974445008503825810173067182655 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-293589180651315556507196458214959449231291040175930591893396175233855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH3) = N3.frac (-293589180651315556507196458214959449231291040175930591893396175233855) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-293589180651315556507196458214959449231291040175930591893396175233855 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297463942742109716260731880993798867663132202156250214711009849567137733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH3)) = N3.frac (297463942742109716260731880993798867663132202156250214711009849567137733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297463942742109716260731880993798867663132202156250214711009849567137733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297463942742109716260731880993798867663132202156250214711009849567137733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH3)) = q11EdgeS005G034082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082E0AtanDown ^ 2) 2 3 q11EdgeS005G034082E0AtanH3 q11EdgeS005G034082E0AtanH2 q11EdgeS005G034082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_af3adb1e7d6ee87d : q11EdgeS005G034082E0AtanH1 = N3.frac (37489076158935463784917653904086543105983145220824453676463423488808705766905322526909147354427) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanH1_exact : hsum (-q11EdgeS005G034082E0AtanDown ^ 2) 1 5 = q11EdgeS005G034082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22852652929 : Int) * (22852652929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0AtanDown ^ 2) = (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) := pow_two q11EdgeS005G034082E0AtanDown
  have hBridge8 : (q11EdgeS005G034082E0AtanDown ^ 2) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E0AtanDown ^ 2)) = N3.frac (-522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E0AtanH1 = N3.frac (37489076158935463784917653904086543105983145220824453676463423488808705766905322526909147354427) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_af3adb1e7d6ee87d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082E0AtanH2 = N3.frac (297463942742109716260731880993798867663132202156250214711009849567137733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c90c9697e2cd7b4e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-522243745893332279041 : Int) * (297463942742109716260731880993798867663132202156250214711009849567137733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-155348683725839089323222417718765310247990694122048235292452015260260652721139803360036154053 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH2) = N3.frac (-155348683725839089323222417718765310247990694122048235292452015260260652721139803360036154053) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-155348683725839089323222417718765310247990694122048235292452015260260652721139803360036154053 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37489076158935463784917653904086543105983145220824453676463423488808705766905322526909147354427 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH2)) = N3.frac (37489076158935463784917653904086543105983145220824453676463423488808705766905322526909147354427) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37489076158935463784917653904086543105983145220824453676463423488808705766905322526909147354427 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37489076158935463784917653904086543105983145220824453676463423488808705766905322526909147354427 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH2)) = q11EdgeS005G034082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082E0AtanDown ^ 2) 1 4 q11EdgeS005G034082E0AtanH2 q11EdgeS005G034082E0AtanH1 q11EdgeS005G034082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bde1cb0f82a353e0 : q11EdgeS005G034082E0AtanH0 = N3.frac (8513418531343356530744628915396448529982155963317003869428924637302868895685418327856685007947744838997390006460155333) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanH0_exact : hsum (-q11EdgeS005G034082E0AtanDown ^ 2) 0 6 = q11EdgeS005G034082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22852652929 : Int) * (22852652929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E0AtanDown ^ 2) = (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) := pow_two q11EdgeS005G034082E0AtanDown
  have hBridge8 : (q11EdgeS005G034082E0AtanDown ^ 2) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E0AtanDown ^ 2)) = N3.frac (-522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E0AtanH0 = N3.frac (8513418531343356530744628915396448529982155963317003869428924637302868895685418327856685007947744838997390006460155333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bde1cb0f82a353e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082E0AtanH1 = N3.frac (37489076158935463784917653904086543105983145220824453676463423488808705766905322526909147354427) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_af3adb1e7d6ee87d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-522243745893332279041 : Int) * (37489076158935463784917653904086543105983145220824453676463423488808705766905322526909147354427 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-19578435563322873664550706290902834680425072443169424598627653054095225454446345177717027875769704464795367690664507 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH1) = N3.frac (-19578435563322873664550706290902834680425072443169424598627653054095225454446345177717027875769704464795367690664507) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-19578435563322873664550706290902834680425072443169424598627653054095225454446345177717027875769704464795367690664507 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8513418531343356530744628915396448529982155963317003869428924637302868895685418327856685007947744838997390006460155333 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH1)) = N3.frac (8513418531343356530744628915396448529982155963317003869428924637302868895685418327856685007947744838997390006460155333) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8513418531343356530744628915396448529982155963317003869428924637302868895685418327856685007947744838997390006460155333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8513418531343356530744628915396448529982155963317003869428924637302868895685418327856685007947744838997390006460155333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082E0AtanDown ^ 2)) * q11EdgeS005G034082E0AtanH1)) = q11EdgeS005G034082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082E0AtanDown ^ 2) 0 5 q11EdgeS005G034082E0AtanH1 q11EdgeS005G034082E0AtanH0 q11EdgeS005G034082E0AtanH1_exact hBridge33
theorem q11EdgeS005G034082E0AtanP0_exact : (q11EdgeS005G034082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G034082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a81093275527b562 : q11EdgeS005G034082E0AtanP1 = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanP1_exact : (q11EdgeS005G034082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G034082E0AtanP1 = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a81093275527b562
  have hBridge2 : q11EdgeS005G034082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22852652929 : Int) * (22852652929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E0AtanDown ^ 2) = (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) := pow_two q11EdgeS005G034082E0AtanDown
  have hBridge10 : (q11EdgeS005G034082E0AtanDown ^ 2) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (522243745893332279041 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082E0AtanP0 * (q11EdgeS005G034082E0AtanDown ^ 2)) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (522243745893332279041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (522243745893332279041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082E0AtanP0 * (q11EdgeS005G034082E0AtanDown ^ 2)) = q11EdgeS005G034082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E0AtanDown ^ 2) 0 q11EdgeS005G034082E0AtanP0 q11EdgeS005G034082E0AtanP1 q11EdgeS005G034082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_40bc7e597449ac6d : q11EdgeS005G034082E0AtanP2 = N3.frac (272738530124699415669556257866587087879681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanP2_exact : (q11EdgeS005G034082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G034082E0AtanP2 = N3.frac (272738530124699415669556257866587087879681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_40bc7e597449ac6d
  have hBridge2 : q11EdgeS005G034082E0AtanP1 = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a81093275527b562
  have hBridge3 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22852652929 : Int) * (22852652929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E0AtanDown ^ 2) = (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) := pow_two q11EdgeS005G034082E0AtanDown
  have hBridge10 : (q11EdgeS005G034082E0AtanDown ^ 2) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (522243745893332279041 : Int) * (522243745893332279041 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (272738530124699415669556257866587087879681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082E0AtanP1 * (q11EdgeS005G034082E0AtanDown ^ 2)) = N3.frac (272738530124699415669556257866587087879681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272738530124699415669556257866587087879681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (272738530124699415669556257866587087879681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082E0AtanP1 * (q11EdgeS005G034082E0AtanDown ^ 2)) = q11EdgeS005G034082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E0AtanDown ^ 2) 1 q11EdgeS005G034082E0AtanP1 q11EdgeS005G034082E0AtanP2 q11EdgeS005G034082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7afa5531b3dc90e3 : q11EdgeS005G034082E0AtanP3 = N3.frac (142435991621764472537170905521597829944050442585403776126065921) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanP3_exact : (q11EdgeS005G034082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G034082E0AtanP3 = N3.frac (142435991621764472537170905521597829944050442585403776126065921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7afa5531b3dc90e3
  have hBridge2 : q11EdgeS005G034082E0AtanP2 = N3.frac (272738530124699415669556257866587087879681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_40bc7e597449ac6d
  have hBridge3 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22852652929 : Int) * (22852652929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E0AtanDown ^ 2) = (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) := pow_two q11EdgeS005G034082E0AtanDown
  have hBridge10 : (q11EdgeS005G034082E0AtanDown ^ 2) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272738530124699415669556257866587087879681 : Int) * (522243745893332279041 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (142435991621764472537170905521597829944050442585403776126065921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082E0AtanP2 * (q11EdgeS005G034082E0AtanDown ^ 2)) = N3.frac (142435991621764472537170905521597829944050442585403776126065921) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142435991621764472537170905521597829944050442585403776126065921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (142435991621764472537170905521597829944050442585403776126065921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082E0AtanP2 * (q11EdgeS005G034082E0AtanDown ^ 2)) = q11EdgeS005G034082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E0AtanDown ^ 2) 2 q11EdgeS005G034082E0AtanP2 q11EdgeS005G034082E0AtanP3 q11EdgeS005G034082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c94c800a28837e2b : q11EdgeS005G034082E0AtanP4 = N3.frac (74386305814581570658697423313996569709980723876467285774701734307819960332332661761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanP4_exact : (q11EdgeS005G034082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G034082E0AtanP4 = N3.frac (74386305814581570658697423313996569709980723876467285774701734307819960332332661761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c94c800a28837e2b
  have hBridge2 : q11EdgeS005G034082E0AtanP3 = N3.frac (142435991621764472537170905521597829944050442585403776126065921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7afa5531b3dc90e3
  have hBridge3 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22852652929 : Int) * (22852652929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E0AtanDown ^ 2) = (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) := pow_two q11EdgeS005G034082E0AtanDown
  have hBridge10 : (q11EdgeS005G034082E0AtanDown ^ 2) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142435991621764472537170905521597829944050442585403776126065921 : Int) * (522243745893332279041 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (74386305814581570658697423313996569709980723876467285774701734307819960332332661761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082E0AtanP3 * (q11EdgeS005G034082E0AtanDown ^ 2)) = N3.frac (74386305814581570658697423313996569709980723876467285774701734307819960332332661761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74386305814581570658697423313996569709980723876467285774701734307819960332332661761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (74386305814581570658697423313996569709980723876467285774701734307819960332332661761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082E0AtanP3 * (q11EdgeS005G034082E0AtanDown ^ 2)) = q11EdgeS005G034082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E0AtanDown ^ 2) 3 q11EdgeS005G034082E0AtanP3 q11EdgeS005G034082E0AtanP4 q11EdgeS005G034082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c3a83dcd817f639a : q11EdgeS005G034082E0AtanP5 = N3.frac (38847782991774043171561203659683424220020779688130501157708904531904618440928917655875887435715922451201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanP5_exact : (q11EdgeS005G034082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G034082E0AtanP5 = N3.frac (38847782991774043171561203659683424220020779688130501157708904531904618440928917655875887435715922451201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c3a83dcd817f639a
  have hBridge2 : q11EdgeS005G034082E0AtanP4 = N3.frac (74386305814581570658697423313996569709980723876467285774701734307819960332332661761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c94c800a28837e2b
  have hBridge3 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22852652929 : Int) * (22852652929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E0AtanDown ^ 2) = (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) := pow_two q11EdgeS005G034082E0AtanDown
  have hBridge10 : (q11EdgeS005G034082E0AtanDown ^ 2) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74386305814581570658697423313996569709980723876467285774701734307819960332332661761 : Int) * (522243745893332279041 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (38847782991774043171561203659683424220020779688130501157708904531904618440928917655875887435715922451201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082E0AtanP4 * (q11EdgeS005G034082E0AtanDown ^ 2)) = N3.frac (38847782991774043171561203659683424220020779688130501157708904531904618440928917655875887435715922451201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38847782991774043171561203659683424220020779688130501157708904531904618440928917655875887435715922451201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (38847782991774043171561203659683424220020779688130501157708904531904618440928917655875887435715922451201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082E0AtanP4 * (q11EdgeS005G034082E0AtanDown ^ 2)) = q11EdgeS005G034082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E0AtanDown ^ 2) 4 q11EdgeS005G034082E0AtanP4 q11EdgeS005G034082E0AtanP5 q11EdgeS005G034082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6321988074f584c0 : q11EdgeS005G034082E0AtanP6 = N3.frac (20288011709275359015439503838098670802409499089191185912504115738430924568932625323669790952231759985031272372528008437578241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanP6_exact : (q11EdgeS005G034082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G034082E0AtanP6 = N3.frac (20288011709275359015439503838098670802409499089191185912504115738430924568932625323669790952231759985031272372528008437578241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6321988074f584c0
  have hBridge2 : q11EdgeS005G034082E0AtanP5 = N3.frac (38847782991774043171561203659683424220020779688130501157708904531904618440928917655875887435715922451201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c3a83dcd817f639a
  have hBridge3 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22852652929 : Int) * (22852652929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522243745893332279041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E0AtanDown ^ 2) = (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanDown) := pow_two q11EdgeS005G034082E0AtanDown
  have hBridge10 : (q11EdgeS005G034082E0AtanDown ^ 2) = N3.frac (522243745893332279041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38847782991774043171561203659683424220020779688130501157708904531904618440928917655875887435715922451201 : Int) * (522243745893332279041 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (20288011709275359015439503838098670802409499089191185912504115738430924568932625323669790952231759985031272372528008437578241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082E0AtanP5 * (q11EdgeS005G034082E0AtanDown ^ 2)) = N3.frac (20288011709275359015439503838098670802409499089191185912504115738430924568932625323669790952231759985031272372528008437578241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20288011709275359015439503838098670802409499089191185912504115738430924568932625323669790952231759985031272372528008437578241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (20288011709275359015439503838098670802409499089191185912504115738430924568932625323669790952231759985031272372528008437578241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082E0AtanP5 * (q11EdgeS005G034082E0AtanDown ^ 2)) = q11EdgeS005G034082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E0AtanDown ^ 2) 5 q11EdgeS005G034082E0AtanP5 q11EdgeS005G034082E0AtanP6 q11EdgeS005G034082E0AtanP5_exact hBridge19
def q11EdgeS005G034082E0AtanSeries : QI := ⟨((191101295456742410840512249616121621170624930192692223939176916058058155725602855778346821969520833548647568292304477429683657322806791899648368130284791 : Rat) / (45045 * 2 ^ 494)), ((191101295458841012651798734904508080741135004368744198118297124480246259880094240219934040340541414095536410024412626124797922659217928156574256102744841 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G034082E0AtanShifted : QI := ⟨((72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G034082E0AtanPositive : QI := ⟨((72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G034082E0AtanValue : QI := ⟨((-360557764369 : Rat) / 1099511627776), ((-360557764367 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_30f09c30405032a8 : q11EdgeS005G034082E0AtanSeries.lo = N3.frac (191101295456742410840512249616121621170624930192692223939176916058058155725602855778346821969520833548647568292304477429683657322806791899648368130284791) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9f22c664c3f0c1e : q11EdgeS005G034082E0AtanSeries.hi = N3.frac (191101295458841012651798734904508080741135004368744198118297124480246259880094240219934040340541414095536410024412626124797922659217928156574256102744841) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanSeries_exact : atser q11EdgeS005G034082E0AtanRatio = q11EdgeS005G034082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082E0AtanRatio q11EdgeS005G034082E0AtanDown q11EdgeS005G034082E0AtanUp q11EdgeS005G034082E0AtanH0 q11EdgeS005G034082E0AtanP6 q11EdgeS005G034082E0AtanSeries
    q11EdgeS005G034082E0AtanDown_exact q11EdgeS005G034082E0AtanUp_exact q11EdgeS005G034082E0AtanH0_exact q11EdgeS005G034082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082E0AtanDown = N3.frac (22852652929) (274877906944) := by simp only [q11EdgeS005G034082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082E0AtanUp = N3.frac (91410611717) (1099511627776) := by simp only [q11EdgeS005G034082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082E0AtanH0 = N3.frac (8513418531343356530744628915396448529982155963317003869428924637302868895685418327856685007947744838997390006460155333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bde1cb0f82a353e0
  have hBridge7 : q11EdgeS005G034082E0AtanP6 = N3.frac (20288011709275359015439503838098670802409499089191185912504115738430924568932625323669790952231759985031272372528008437578241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6321988074f584c0
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (22852652929 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G034082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22852652929 : Int) * (8513418531343356530744628915396448529982155963317003869428924637302868895685418327856685007947744838997390006460155333 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (194554198936106634927012522534452742694894460792831145032209248169979669529088370612684354939107419373858338154486997692477420357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanH0) = N3.frac (194554198936106634927012522534452742694894460792831145032209248169979669529088370612684354939107419373858338154486997692477420357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22852652929 : Int) * (20288011709275359015439503838098670802409499089191185912504115738430924568932625323669790952231759985031272372528008437578241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (463634890211557829671710133608032331103690219618027786984370718254408466214396222506622021233336828908749902740648971155559102855317889 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanP6) = N3.frac (463634890211557829671710133608032331103690219618027786984370718254408466214396222506622021233336828908749902740648971155559102855317889) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (463634890211557829671710133608032331103690219618027786984370718254408466214396222506622021233336828908749902740648971155559102855317889 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (463634890211557829671710133608032331103690219618027786984370718254408466214396222506622021233336828908749902740648971155559102855317889 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanP6) / (13 : Rat)) = N3.frac (463634890211557829671710133608032331103690219618027786984370718254408466214396222506622021233336828908749902740648971155559102855317889) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((194554198936106634927012522534452742694894460792831145032209248169979669529088370612684354939107419373858338154486997692477420357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (463634890211557829671710133608032331103690219618027786984370718254408466214396222506622021233336828908749902740648971155559102855317889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (191101295456742410840512249616121621170624930192692223939176916058058155725602855778346821969520833548647568292304477429683657322806791899648368130284791 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanH0) - ((q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanP6) / (13 : Rat))) = N3.frac (191101295456742410840512249616121621170624930192692223939176916058058155725602855778346821969520833548647568292304477429683657322806791899648368130284791) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((194554198936106634927012522534452742694894460792831145032209248169979669529088370612684354939107419373858338154486997692477420357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (463634890211557829671710133608032331103690219618027786984370718254408466214396222506622021233336828908749902740648971155559102855317889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (191101295456745623830301415711881246121850833856746772512398868990621957414680358829017687735342804439254715316528815066509650020176899924231155483255561 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanH0) + ((q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanP6) / (13 : Rat))) = N3.frac (191101295456745623830301415711881246121850833856746772512398868990621957414680358829017687735342804439254715316528815066509650020176899924231155483255561) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((91410611717 : Int) * 274877906944 - (22852652929 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082E0AtanUp - q11EdgeS005G034082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((191101295456745623830301415711881246121850833856746772512398868990621957414680358829017687735342804439254715316528815066509650020176899924231155483255561 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (191101295458841012651798734904508080741135004368744198118297124480246259880094240219934040340541414095536410024412626124797922659217928156574256102744841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanH0) + ((q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G034082E0AtanUp - q11EdgeS005G034082E0AtanDown)) = N3.frac (191101295458841012651798734904508080741135004368744198118297124480246259880094240219934040340541414095536410024412626124797922659217928156574256102744841) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G034082E0AtanSeries.lo = N3.frac (191101295456742410840512249616121621170624930192692223939176916058058155725602855778346821969520833548647568292304477429683657322806791899648368130284791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30f09c30405032a8
  have hBridge52 : q11EdgeS005G034082E0AtanSeries.hi = N3.frac (191101295458841012651798734904508080741135004368744198118297124480246259880094240219934040340541414095536410024412626124797922659217928156574256102744841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9f22c664c3f0c1e
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (191101295456742410840512249616121621170624930192692223939176916058058155725602855778346821969520833548647568292304477429683657322806791899648368130284791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (191101295456742410840512249616121621170624930192692223939176916058058155725602855778346821969520833548647568292304477429683657322806791899648368130284791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanH0) - ((q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanP6) / (13 : Rat))) = q11EdgeS005G034082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (191101295458841012651798734904508080741135004368744198118297124480246259880094240219934040340541414095536410024412626124797922659217928156574256102744841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (191101295458841012651798734904508080741135004368744198118297124480246259880094240219934040340541414095536410024412626124797922659217928156574256102744841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanH0) + ((q11EdgeS005G034082E0AtanDown * q11EdgeS005G034082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G034082E0AtanUp - q11EdgeS005G034082E0AtanDown)) = q11EdgeS005G034082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b71dc8f4c8dc2f37 : q11EdgeS005G034082E0AtanShifted.lo = N3.frac (72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_481114d42ff813f6 : q11EdgeS005G034082E0AtanShifted.hi = N3.frac (72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanShifted_exact : atanS q11EdgeS005G034082E0AtanReduced = q11EdgeS005G034082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082E0AtanReduced q11EdgeS005G034082E0AtanRatio q11EdgeS005G034082E0AtanIndex q11EdgeS005G034082E0AtanSeries q11EdgeS005G034082E0AtanShifted
    q11EdgeS005G034082E0AtanIndex_exact q11EdgeS005G034082E0AtanRatio_exact q11EdgeS005G034082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082E0AtanSeries.lo = N3.frac (191101295456742410840512249616121621170624930192692223939176916058058155725602855778346821969520833548647568292304477429683657322806791899648368130284791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30f09c30405032a8
  have hBridge9 : q11EdgeS005G034082E0AtanSeries.hi = N3.frac (191101295458841012651798734904508080741135004368744198118297124480246259880094240219934040340541414095536410024412626124797922659217928156574256102744841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9f22c664c3f0c1e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (191101295456742410840512249616121621170624930192692223939176916058058155725602855778346821969520833548647568292304477429683657322806791899648368130284791 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G034082E0AtanSeries.lo) = N3.frac (72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (191101295458841012651798734904508080741135004368744198118297124480246259880094240219934040340541414095536410024412626124797922659217928156574256102744841 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G034082E0AtanSeries.hi) = N3.frac (72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082E0AtanShifted.lo = N3.frac (72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b71dc8f4c8dc2f37
  have hBridge21 : q11EdgeS005G034082E0AtanShifted.hi = N3.frac (72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_481114d42ff813f6
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G034082E0AtanSeries.lo) = q11EdgeS005G034082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G034082E0AtanSeries.hi) = q11EdgeS005G034082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5369fe9a6b49880d : q11EdgeS005G034082E0AtanPositive.lo = N3.frac (72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f754d61d8c7c7bf : q11EdgeS005G034082E0AtanPositive.hi = N3.frac (72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E0AtanPositive_exact : atanP q11EdgeS005G034082E0AtanMagnitude = q11EdgeS005G034082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082E0AtanMagnitude q11EdgeS005G034082E0AtanReduced q11EdgeS005G034082E0AtanShifted q11EdgeS005G034082E0AtanPositive
    q11EdgeS005G034082E0AtanReduced_exact q11EdgeS005G034082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082E0AtanMagnitude = N3.frac (28681297924906899205631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (28681297924906899205631 : Int) * 1 ≤ (1 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G034082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082E0AtanShifted.lo = N3.frac (72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b71dc8f4c8dc2f37
  have hBridge10 : q11EdgeS005G034082E0AtanShifted.hi = N3.frac (72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_481114d42ff813f6
  have hBridge11 : q11EdgeS005G034082E0AtanPositive.lo = N3.frac (72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5369fe9a6b49880d
  have hBridge12 : q11EdgeS005G034082E0AtanPositive.hi = N3.frac (72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f754d61d8c7c7bf
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G034082E0AtanShifted.lo = q11EdgeS005G034082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G034082E0AtanShifted.hi = q11EdgeS005G034082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G034082E0AtanValue_exact : atanI q11EdgeS005G034082E0AtanArgument = q11EdgeS005G034082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082E0AtanArgument q11EdgeS005G034082E0AtanMagnitude q11EdgeS005G034082E0AtanPositive q11EdgeS005G034082E0AtanValue
    q11EdgeS005G034082E0AtanMagnitude_exact q11EdgeS005G034082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082E0AtanArgument = N3.frac (-28681297924906899205631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-28681297924906899205631 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G034082E0AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082E0AtanPositive.lo = N3.frac (72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5369fe9a6b49880d
  have hBridge10 : q11EdgeS005G034082E0AtanPositive.hi = N3.frac (72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f754d61d8c7c7bf
  have hBridge11 : (-q11EdgeS005G034082E0AtanPositive.hi) = N3.frac (-72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-360557764369 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 217357373134752112190750623536029338256022685743843654500161361062291605530040200568322697409710557496718769957495235116010574031448194227576729190060720611697337827328 rfl
  have hInt14 : (-72050925155715382936279881430969538768419073289182919459570164681976874988776992252525329226614245725742513308430286605045191892954132831919943543745743547007750093497 : Int) * 1099511627776 < ((-360557764369 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2360069754285184782036950239022499622798569469193260328667897135091003806110334366551034484812873504678736468073141959497947944291713290582397337939279388302662172671 rfl
  have hBridge15 : (rdn (-q11EdgeS005G034082E0AtanPositive.hi)) = N3.frac (-360557764369) 1099511627776 := root129_rdn_cert (-360557764369 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G034082E0AtanPositive.lo) = N3.frac (-72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-360557764367 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 217694280016032341556886501901944219135334789265168333032630940814551049602023063282306931124670879512767208064978435021374624558506152291455848136650403587280584310783 rfl
  have hInt19 : (-72050925155515244671061690852863348752176013345485281014838198095643274746680809066331978271569895272052342553233831153191564385709539022016564441873803030982662309191 : Int) * 1099511627776 ≤ (-360557764367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2023162873004955415901071873107618743486465947868581796198317382831559734127471652566800769852551488630298360589942054133897417233755226703278391349596412719415689216 rfl
  have hBridge20 : (rup (-q11EdgeS005G034082E0AtanPositive.lo)) = N3.frac (-360557764367) 1099511627776 := root129_rup_cert (-360557764367 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082E0AtanValue.lo = N3.frac (-360557764369) (1099511627776) := by simp only [q11EdgeS005G034082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G034082E0AtanValue.hi = N3.frac (-360557764367) (1099511627776) := by simp only [q11EdgeS005G034082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-360557764369 : Int) * 1099511627776 = (-360557764369 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G034082E0AtanPositive.hi)) = q11EdgeS005G034082E0AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-360557764367 : Int) * 1099511627776 = (-360557764367 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G034082E0AtanPositive.lo)) = q11EdgeS005G034082E0AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G034082E0 : EV := ⟨⟨((33342626159 : Rat) / 274877906944), ((66685252319 : Rat) / 549755813888)⟩, ⟨((-2488015887517 : Rat) / 2199023255552), ((-1244007943757 : Rat) / 1099511627776)⟩, ⟨((-360557764369 : Rat) / 1099511627776), ((-360557764367 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G034082E0AtU_exact : edge q11EdgeS005G034082E0U q11EdgeS005G034082Y = q11EdgeS005G034082E0 := by
  refine q11Edge082_exact q11EdgeS005G034082E0U q11EdgeS005G034082Y q11EdgeS005G034082E0LogArgument q11EdgeS005G034082E0AtanArgument q11EdgeS005G034082E0LogValue q11EdgeS005G034082E0AtanValue q11EdgeS005G034082E0
    q11EdgeS005G034082E0LogArgument_exact q11EdgeS005G034082E0AtanArgument_exact q11EdgeS005G034082E0LogValue_exact q11EdgeS005G034082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082E0U = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (276060572069952724405000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-28681297924906899205631 : Int) * 1 < (0 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G034082E0U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082E0LogValue.lo = N3.frac (-2488015887517) (1099511627776) := by simp only [q11EdgeS005G034082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082E0LogValue.hi = N3.frac (-1244007943757) (549755813888) := by simp only [q11EdgeS005G034082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-2488015887517 : Int) * (2199023255552 : Int) = (-2488015887517 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.lo) = N3.frac (-2488015887517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1244007943757 : Int) * (1099511627776 : Int) = (-1244007943757 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.hi) = N3.frac (-1244007943757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082E0AtanValue.lo = N3.frac (-360557764369) (1099511627776) := by simp only [q11EdgeS005G034082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082E0AtanValue.hi = N3.frac (-360557764367) (1099511627776) := by simp only [q11EdgeS005G034082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1244007943757 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2343519571533 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.hi) - (1 : Rat)) = N3.frac (-2343519571533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (303531808961407481749907471073280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-28681297924906899205631 : Int) * (-2343519571533 : Int) * (303531808961407481749907471073280000 : Int) = (67215183023988138435295979180902323 : Int) * 276060572069952724405000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.hi) - (1 : Rat))) = N3.frac (67215183023988138435295979180902323) (303531808961407481749907471073280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (-360557764369 : Int) * (474268451502199190234230423552 : Int) = (-47495070651160465652198515625 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082E0AtanValue.lo) = N3.frac (-47495070651160465652198515625) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (303531808961407481749907471073280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (303531808961407481749907471073280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((67215183023988138435295979180902323 : Int) * 474268451502199190234230423552 + (-47495070651160465652198515625 : Int) * 303531808961407481749907471073280000) * (303531808961407481749907471073280000 : Int) = (36818337807245440417888929180902323 : Int) * 303531808961407481749907471073280000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082E0AtanValue.lo)) = N3.frac (36818337807245440417888929180902323) (303531808961407481749907471073280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-2488015887517 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4687039143069 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.lo) - (1 : Rat)) = N3.frac (-4687039143069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-28681297924906899205631 : Int) * (-4687039143069 : Int) * (607063617922814963499814942146560000 : Int) = (134430366048062320764366679059421539 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.lo) - (1 : Rat))) = N3.frac (134430366048062320764366679059421539) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (-360557764367 : Int) * (474268451502199190234230423552 : Int) = (-47495070650897012328793984375 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082E0AtanValue.hi) = N3.frac (-47495070650897012328793984375) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((134430366048062320764366679059421539 : Int) * 474268451502199190234230423552 + (-47495070650897012328793984375 : Int) * 607063617922814963499814942146560000) * (607063617922814963499814942146560000 : Int) = (73636675614914144983510379059421539 : Int) * 607063617922814963499814942146560000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082E0AtanValue.hi)) = N3.frac (73636675614914144983510379059421539) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (303531808961407481749907471073280000 : Nat) := by decide +kernel
  have hInt79 : (133370504636 : Int) * 303531808961407481749907471073280000 ≤ (36818337807245440417888929180902323 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (36818337807245440417888929180902323 : Int) * 1099511627776 < ((133370504636 : Int)+1) * 303531808961407481749907471073280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082E0AtanValue.lo))) = N3.frac (133370504636) 1099511627776 := root129_rdn_cert (133370504636 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt83 : ((133370504638 : Int)-1) * 607063617922814963499814942146560000 < (73636675614914144983510379059421539 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (73636675614914144983510379059421539 : Int) * 1099511627776 ≤ (133370504638 : Int) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082E0AtanValue.hi))) = N3.frac (133370504638) 1099511627776 := root129_rup_cert (133370504638 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082E0.g.lo = N3.frac (33342626159) (274877906944) := by simp only [q11EdgeS005G034082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (133370504636 : Int) * 274877906944 = (33342626159 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082E0AtanValue.lo))) = q11EdgeS005G034082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082E0.g.hi = N3.frac (66685252319) (549755813888) := by simp only [q11EdgeS005G034082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (133370504638 : Int) * 549755813888 = (66685252319 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082E0AtanValue.hi))) = q11EdgeS005G034082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082E0.l.lo = N3.frac (-2488015887517) (2199023255552) := by simp only [q11EdgeS005G034082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-2488015887517 : Int) * 2199023255552 = (-2488015887517 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.lo) = q11EdgeS005G034082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082E0.l.hi = N3.frac (-1244007943757) (1099511627776) := by simp only [q11EdgeS005G034082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1244007943757 : Int) * 1099511627776 = (-1244007943757 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E0LogValue.hi) = q11EdgeS005G034082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082E0.a.lo = N3.frac (-360557764369) (1099511627776) := by simp only [q11EdgeS005G034082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-360557764369 : Int) * 1099511627776 = (-360557764369 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082E0AtanValue.lo = q11EdgeS005G034082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082E0.a.hi = N3.frac (-360557764367) (1099511627776) := by simp only [q11EdgeS005G034082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-360557764367 : Int) * 1099511627776 = (-360557764367 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082E0AtanValue.hi = q11EdgeS005G034082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082E0_exact : edge (q11EdgeS005G034082X) q11EdgeS005G034082Y = q11EdgeS005G034082E0 := by
  rw [q11EdgeS005G034082E0U_exact]
  exact q11EdgeS005G034082E0AtU_exact

end Li2Lean.P0.Q11Data
end
