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

def q11EdgeS005G034082E2U : Rat := ((-580802442064812348015631 : Rat) / 276060572069952724405000)
def q11EdgeS005G034082E2LogArgument : Rat := ((344438820438409899412926620897103267623420328161 : Rat) / 76209439451589562229298702971681882604025000000)
def q11EdgeS005G034082E2AtanArgument : Rat := ((-580802442064812348015631 : Rat) / 84305063489450000000000)
theorem q11EdgeS005G034082E2U_exact : q11EdgeS005G034082X - 2 = q11EdgeS005G034082E2U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 1 - (2 : Int) * 276060572069952724405000) * (276060572069952724405000 : Int) = (-580802442064812348015631 : Int) * 276060572069952724405000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X - (2 : Rat)) = N3.frac (-580802442064812348015631) (276060572069952724405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082E2U = N3.frac (-580802442064812348015631) (276060572069952724405000) := by simp only [q11EdgeS005G034082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-580802442064812348015631 : Int) * 276060572069952724405000 = (-580802442064812348015631 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X - (2 : Rat)) = q11EdgeS005G034082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082E2LogArgument_exact : q11EdgeS005G034082E2U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082E2LogArgument := by
  have hBridge1 : q11EdgeS005G034082E2U = N3.frac (-580802442064812348015631) (276060572069952724405000) := by simp only [q11EdgeS005G034082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-580802442064812348015631 : Int) * (-580802442064812348015631 : Int) * (76209439451589562229298702971681882604025000000 : Int) = (337331476708449704002665318397103267623420328161 : Int) * 276060572069952724405000 * 276060572069952724405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E2U * q11EdgeS005G034082E2U) = N3.frac (337331476708449704002665318397103267623420328161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2U ^ 2) = (q11EdgeS005G034082E2U * q11EdgeS005G034082E2U) := pow_two q11EdgeS005G034082E2U
  have hBridge8 : (q11EdgeS005G034082E2U ^ 2) = N3.frac (337331476708449704002665318397103267623420328161) (76209439451589562229298702971681882604025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((337331476708449704002665318397103267623420328161 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 76209439451589562229298702971681882604025000000) * (76209439451589562229298702971681882604025000000 : Int) = (344438820438409899412926620897103267623420328161 : Int) * 76209439451589562229298702971681882604025000000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082E2U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (344438820438409899412926620897103267623420328161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082E2LogArgument = N3.frac (344438820438409899412926620897103267623420328161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (344438820438409899412926620897103267623420328161 : Int) * 76209439451589562229298702971681882604025000000 = (344438820438409899412926620897103267623420328161 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082E2U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082E2AtanArgument_exact : q11EdgeS005G034082E2U / q11EdgeS005G034082Y = q11EdgeS005G034082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G034082E2U = N3.frac (-580802442064812348015631) (276060572069952724405000) := by simp only [q11EdgeS005G034082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-580802442064812348015631 : Int) * 55212114413990544881 * (84305063489450000000000 : Int) = (-580802442064812348015631 : Int) * 276060572069952724405000 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E2U / q11EdgeS005G034082Y) = N3.frac (-580802442064812348015631) (84305063489450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082E2AtanArgument = N3.frac (-580802442064812348015631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-580802442064812348015631 : Int) * 84305063489450000000000 = (-580802442064812348015631 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082E2U / q11EdgeS005G034082Y) = q11EdgeS005G034082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082E2LogK : Int := 2
def q11EdgeS005G034082E2LogDown : Rat := ((1242347702773 : Rat) / 1099511627776)
def q11EdgeS005G034082E2LogUp : Rat := ((621173851387 : Rat) / 549755813888)
def q11EdgeS005G034082E2LogY : Rat := ((142836074997 : Rat) / 2341859330549)
theorem q11EdgeS005G034082E2LogK_exact : logRed q11EdgeS005G034082E2LogArgument = q11EdgeS005G034082E2LogK := by
  have hBridge1 : q11EdgeS005G034082E2LogArgument = N3.frac (344438820438409899412926620897103267623420328161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (76209439451589562229298702971681882604025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (23505356965072209189484524456999281059259921441 : Int) * 344438820438409899412926620897103267623420328161 + (-106235624947433804985414619940671481713771723812 : Int) * 76209439451589562229298702971681882604025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082E2LogArgument.num = (344438820438409899412926620897103267623420328161 : Int) ∧ q11EdgeS005G034082E2LogArgument.den = (76209439451589562229298702971681882604025000000 : Nat) := N3.canonical hInt2 (23505356965072209189484524456999281059259921441) (-106235624947433804985414619940671481713771723812) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 157 ≤ 344438820438409899412926620897103267623420328161 := by decide +kernel
  have hInt6 : (344438820438409899412926620897103267623420328161 : Nat) < 2 ^ (157 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 344438820438409899412926620897103267623420328161 = 157 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 155 ≤ 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hInt9 : (76209439451589562229298702971681882604025000000 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 76209439451589562229298702971681882604025000000 = 155 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (304837757806358248917194811886727530416100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (344438820438409899412926620897103267623420328161 : Int) * 1 * (304837757806358248917194811886727530416100000000 : Int) = (344438820438409899412926620897103267623420328161 : Int) * 76209439451589562229298702971681882604025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082E2LogArgument / pow2z (2 : Int)) = N3.frac (344438820438409899412926620897103267623420328161) (304837757806358248917194811886727530416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (304837757806358248917194811886727530416100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (344438820438409899412926620897103267623420328161 : Int) * 3 ≤ (4 : Int) * 304837757806358248917194811886727530416100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G034082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (304837757806358248917194811886727530416100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 304837757806358248917194811886727530416100000000 ≤ (344438820438409899412926620897103267623420328161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G034082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (157 : Int) - 155 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 344438820438409899412926620897103267623420328161 : Int) - (Nat.log2 76209439451589562229298702971681882604025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G034082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G034082E2LogDown_exact : rdn (q11EdgeS005G034082E2LogArgument / pow2z q11EdgeS005G034082E2LogK) = q11EdgeS005G034082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G034082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G034082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E2LogArgument = N3.frac (344438820438409899412926620897103267623420328161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (304837757806358248917194811886727530416100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (344438820438409899412926620897103267623420328161 : Int) * 1 * (304837757806358248917194811886727530416100000000 : Int) = (344438820438409899412926620897103267623420328161 : Int) * 76209439451589562229298702971681882604025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E2LogArgument / pow2z q11EdgeS005G034082E2LogK) = N3.frac (344438820438409899412926620897103267623420328161) (304837757806358248917194811886727530416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (304837757806358248917194811886727530416100000000 : Nat) := by decide +kernel
  have hInt17 : (1242347702773 : Int) * 304837757806358248917194811886727530416100000000 ≤ (344438820438409899412926620897103267623420328161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (344438820438409899412926620897103267623420328161 : Int) * 1099511627776 < ((1242347702773 : Int)+1) * 304837757806358248917194811886727530416100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G034082E2LogArgument / pow2z q11EdgeS005G034082E2LogK)) = N3.frac (1242347702773) 1099511627776 := root129_rdn_cert (1242347702773 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082E2LogDown = N3.frac (1242347702773) (1099511627776) := by simp only [q11EdgeS005G034082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1242347702773 : Int) * 1099511627776 = (1242347702773 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G034082E2LogArgument / pow2z q11EdgeS005G034082E2LogK)) = q11EdgeS005G034082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082E2LogUp_exact : rup (q11EdgeS005G034082E2LogArgument / pow2z q11EdgeS005G034082E2LogK) = q11EdgeS005G034082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G034082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G034082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E2LogArgument = N3.frac (344438820438409899412926620897103267623420328161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (304837757806358248917194811886727530416100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (344438820438409899412926620897103267623420328161 : Int) * 1 * (304837757806358248917194811886727530416100000000 : Int) = (344438820438409899412926620897103267623420328161 : Int) * 76209439451589562229298702971681882604025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E2LogArgument / pow2z q11EdgeS005G034082E2LogK) = N3.frac (344438820438409899412926620897103267623420328161) (304837757806358248917194811886727530416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (304837757806358248917194811886727530416100000000 : Nat) := by decide +kernel
  have hInt17 : ((1242347702774 : Int)-1) * 304837757806358248917194811886727530416100000000 < (344438820438409899412926620897103267623420328161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (344438820438409899412926620897103267623420328161 : Int) * 1099511627776 ≤ (1242347702774 : Int) * 304837757806358248917194811886727530416100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G034082E2LogArgument / pow2z q11EdgeS005G034082E2LogK)) = N3.frac (1242347702774) 1099511627776 := root129_rup_cert (1242347702774 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082E2LogUp = N3.frac (621173851387) (549755813888) := by simp only [q11EdgeS005G034082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1242347702774 : Int) * 549755813888 = (621173851387 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G034082E2LogArgument / pow2z q11EdgeS005G034082E2LogK)) = q11EdgeS005G034082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082E2LogY_exact : logCoordinate q11EdgeS005G034082E2LogDown = q11EdgeS005G034082E2LogY := by
  have hBridge1 : q11EdgeS005G034082E2LogDown = N3.frac (1242347702773) (1099511627776) := by simp only [q11EdgeS005G034082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1242347702773 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (142836074997 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082E2LogDown - (1 : Rat)) = N3.frac (142836074997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1242347702773 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2341859330549 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082E2LogDown + (1 : Rat)) = N3.frac (2341859330549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (142836074997 : Int) * 1099511627776 * (2341859330549 : Int) = (142836074997 : Int) * 1099511627776 * (2341859330549 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082E2LogDown - (1 : Rat)) / (q11EdgeS005G034082E2LogDown + (1 : Rat))) = N3.frac (142836074997) (2341859330549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082E2LogDown = ((q11EdgeS005G034082E2LogDown - (1 : Rat)) / (q11EdgeS005G034082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082E2LogDown = N3.frac (142836074997) (2341859330549) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (142836074997 : Int) * 2341859330549 = (142836074997 : Int) * 2341859330549 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082E2LogDown = q11EdgeS005G034082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082E2LogH0 : Rat := ((24838047843751909285040849518446881001325518790162165433852727545023463437935601678827903941954406649356917129082067592832476 : Rat) / 24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005)
def q11EdgeS005G034082E2LogH1 : Rat := ((4533434116820844252422992226436683339934308872002603589135128984795524151495302939967853805360449157 : Rat) / 13569932757275059259881882643582465762740541805749101884397392012942851615149307151042017920774884015)
def q11EdgeS005G034082E2LogH2 : Rat := ((165394342380667664566107529984518887087011622549488979115203837737439793376 : Rat) / 824773752873745244506269460470798821422817979153416465859147114805299021005)
def q11EdgeS005G034082E2LogH3 : Rat := ((30164894366824732462010869545370845980250092137205 : Rat) / 210543218858025743150287495986769151089568382699607)
def q11EdgeS005G034082E2LogH4 : Rat := ((5500997787614404760727772 : Rat) / 49358746116714694001772609)
def q11EdgeS005G034082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082E2LogP1 : Rat := ((20402144320548608550009 : Rat) / 5484305124079410444641401)
def q11EdgeS005G034082E2LogP2 : Rat := ((416247492876493844025240081938902977453900081 : Rat) / 30077602694003677592898213712395593012795483242801)
def q11EdgeS005G034082E2LogP3 : Rat := ((8492341422732756274906372718656625537842785511210806862079377650729 : Rat) / 164954750574749048901253892094159764284563595830683293171829422961059804201)
def q11EdgeS005G034082E2LogP4 : Rat := ((173261975325966793426132196224027612076682058109204669860896752692491925828907557531806561 : Rat) / 904662183818337283992125509572164384182702787049940125626492800862856774343287143402801194718325601)
def q11EdgeS005G034082E2LogP5 : Rat := ((3534915825863706564062850104428764010673056709485987276138966527160166962419192278792557398398909664328482809049 : Rat) / 4961443450275776678025532116224566311452186564941098288485421123787311246805282564092550826544701661046692304005505602807001)
def q11EdgeS005G034082E2LogP6 : Rat := ((72119862840262615015772548179251490168708301775604814467025823698037348033021502723510570454919645297908993325970525816231255114231441 : Rat) / 27210069737177671678824690126734138542322913398488837578352776632360642119336806738413941199221745494849693743556613632374614036217950894864457248401)
theorem q11EdgeS005G034082E2LogH6_exact : hsum (q11EdgeS005G034082E2LogY ^ 2) 6 0 = q11EdgeS005G034082E2LogH6 := by
  have hBridge1 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge8 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082E2LogH5_exact : hsum (q11EdgeS005G034082E2LogY ^ 2) 5 1 = q11EdgeS005G034082E2LogH5 := by
  have hBridge1 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge8 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20402144320548608550009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5484305124079410444641401 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH6)) = q11EdgeS005G034082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082E2LogY ^ 2) 5 0 q11EdgeS005G034082E2LogH6 q11EdgeS005G034082E2LogH5 q11EdgeS005G034082E2LogH6_exact hBridge32
theorem q11EdgeS005G034082E2LogH4_exact : hsum (q11EdgeS005G034082E2LogY ^ 2) 4 2 = q11EdgeS005G034082E2LogH4 := by
  have hBridge1 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge8 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E2LogH4 = N3.frac (5500997787614404760727772) (49358746116714694001772609) := by simp only [q11EdgeS005G034082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20402144320548608550009 : Int) * (1 : Int) * (5484305124079410444641401 : Int) = (1854740392777146231819 : Int) * 5484305124079410444641401 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH5) = N3.frac (1854740392777146231819) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49358746116714694001772609 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5484305124079410444641401 + (1854740392777146231819 : Int) * 9) * (49358746116714694001772609 : Int) = (5500997787614404760727772 : Int) * 9 * 5484305124079410444641401 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH5)) = N3.frac (5500997787614404760727772) (49358746116714694001772609) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49358746116714694001772609 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49358746116714694001772609 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5500997787614404760727772 : Int) * 49358746116714694001772609 = (5500997787614404760727772 : Int) * 49358746116714694001772609 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH5)) = q11EdgeS005G034082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082E2LogY ^ 2) 4 1 q11EdgeS005G034082E2LogH5 q11EdgeS005G034082E2LogH4 q11EdgeS005G034082E2LogH5_exact hBridge32
theorem q11EdgeS005G034082E2LogH3_exact : hsum (q11EdgeS005G034082E2LogY ^ 2) 3 3 = q11EdgeS005G034082E2LogH3 := by
  have hBridge1 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge8 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E2LogH3 = N3.frac (30164894366824732462010869545370845980250092137205) (210543218858025743150287495986769151089568382699607) := by simp only [q11EdgeS005G034082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082E2LogH4 = N3.frac (5500997787614404760727772) (49358746116714694001772609) := by simp only [q11EdgeS005G034082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49358746116714694001772609 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30077602694003677592898213712395593012795483242801 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20402144320548608550009 : Int) * (5500997787614404760727772 : Int) * (30077602694003677592898213712395593012795483242801 : Int) = (12470238974436409873236547567893281064944127772 : Int) * 5484305124079410444641401 * 49358746116714694001772609 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH4) = N3.frac (12470238974436409873236547567893281064944127772) (30077602694003677592898213712395593012795483242801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30077602694003677592898213712395593012795483242801 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (210543218858025743150287495986769151089568382699607 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 30077602694003677592898213712395593012795483242801 + (12470238974436409873236547567893281064944127772 : Int) * 7) * (210543218858025743150287495986769151089568382699607 : Int) = (30164894366824732462010869545370845980250092137205 : Int) * 7 * 30077602694003677592898213712395593012795483242801 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH4)) = N3.frac (30164894366824732462010869545370845980250092137205) (210543218858025743150287495986769151089568382699607) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (210543218858025743150287495986769151089568382699607 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (210543218858025743150287495986769151089568382699607 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30164894366824732462010869545370845980250092137205 : Int) * 210543218858025743150287495986769151089568382699607 = (30164894366824732462010869545370845980250092137205 : Int) * 210543218858025743150287495986769151089568382699607 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH4)) = q11EdgeS005G034082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082E2LogY ^ 2) 3 2 q11EdgeS005G034082E2LogH4 q11EdgeS005G034082E2LogH3 q11EdgeS005G034082E2LogH4_exact hBridge32
theorem q11EdgeS005G034082E2LogH2_exact : hsum (q11EdgeS005G034082E2LogY ^ 2) 2 4 = q11EdgeS005G034082E2LogH2 := by
  have hBridge1 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge8 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E2LogH2 = N3.frac (165394342380667664566107529984518887087011622549488979115203837737439793376) (824773752873745244506269460470798821422817979153416465859147114805299021005) := by simp only [q11EdgeS005G034082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082E2LogH3 = N3.frac (30164894366824732462010869545370845980250092137205) (210543218858025743150287495986769151089568382699607) := by simp only [q11EdgeS005G034082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (210543218858025743150287495986769151089568382699607 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (164954750574749048901253892094159764284563595830683293171829422961059804201 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20402144320548608550009 : Int) * (30164894366824732462010869545370845980250092137205 : Int) * (164954750574749048901253892094159764284563595830683293171829422961059804201 : Int) = (87918361183723132970727578071824560489605343761137188674882955275997835 : Int) * 5484305124079410444641401 * 210543218858025743150287495986769151089568382699607 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH3) = N3.frac (87918361183723132970727578071824560489605343761137188674882955275997835) (164954750574749048901253892094159764284563595830683293171829422961059804201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (164954750574749048901253892094159764284563595830683293171829422961059804201 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (824773752873745244506269460470798821422817979153416465859147114805299021005 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 164954750574749048901253892094159764284563595830683293171829422961059804201 + (87918361183723132970727578071824560489605343761137188674882955275997835 : Int) * 5) * (824773752873745244506269460470798821422817979153416465859147114805299021005 : Int) = (165394342380667664566107529984518887087011622549488979115203837737439793376 : Int) * 5 * 164954750574749048901253892094159764284563595830683293171829422961059804201 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH3)) = N3.frac (165394342380667664566107529984518887087011622549488979115203837737439793376) (824773752873745244506269460470798821422817979153416465859147114805299021005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (824773752873745244506269460470798821422817979153416465859147114805299021005 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (824773752873745244506269460470798821422817979153416465859147114805299021005 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (165394342380667664566107529984518887087011622549488979115203837737439793376 : Int) * 824773752873745244506269460470798821422817979153416465859147114805299021005 = (165394342380667664566107529984518887087011622549488979115203837737439793376 : Int) * 824773752873745244506269460470798821422817979153416465859147114805299021005 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH3)) = q11EdgeS005G034082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082E2LogY ^ 2) 2 3 q11EdgeS005G034082E2LogH3 q11EdgeS005G034082E2LogH2 q11EdgeS005G034082E2LogH3_exact hBridge32
theorem q11EdgeS005G034082E2LogH1_exact : hsum (q11EdgeS005G034082E2LogY ^ 2) 1 5 = q11EdgeS005G034082E2LogH1 := by
  have hBridge1 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge8 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E2LogH1 = N3.frac (4533434116820844252422992226436683339934308872002603589135128984795524151495302939967853805360449157) (13569932757275059259881882643582465762740541805749101884397392012942851615149307151042017920774884015) := by simp only [q11EdgeS005G034082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082E2LogH2 = N3.frac (165394342380667664566107529984518887087011622549488979115203837737439793376) (824773752873745244506269460470798821422817979153416465859147114805299021005) := by simp only [q11EdgeS005G034082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (824773752873745244506269460470798821422817979153416465859147114805299021005 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4523310919091686419960627547860821920913513935249700628132464004314283871716435717014005973591628005 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20402144320548608550009 : Int) * (165394342380667664566107529984518887087011622549488979115203837737439793376 : Int) * (4523310919091686419960627547860821920913513935249700628132464004314283871716435717014005973591628005 : Int) = (3374399243052610820788226191953806340264978917634320334221660160413426592955740984615943922940384 : Int) * 5484305124079410444641401 * 824773752873745244506269460470798821422817979153416465859147114805299021005 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH2) = N3.frac (3374399243052610820788226191953806340264978917634320334221660160413426592955740984615943922940384) (4523310919091686419960627547860821920913513935249700628132464004314283871716435717014005973591628005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4523310919091686419960627547860821920913513935249700628132464004314283871716435717014005973591628005 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13569932757275059259881882643582465762740541805749101884397392012942851615149307151042017920774884015 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4523310919091686419960627547860821920913513935249700628132464004314283871716435717014005973591628005 + (3374399243052610820788226191953806340264978917634320334221660160413426592955740984615943922940384 : Int) * 3) * (13569932757275059259881882643582465762740541805749101884397392012942851615149307151042017920774884015 : Int) = (4533434116820844252422992226436683339934308872002603589135128984795524151495302939967853805360449157 : Int) * 3 * 4523310919091686419960627547860821920913513935249700628132464004314283871716435717014005973591628005 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH2)) = N3.frac (4533434116820844252422992226436683339934308872002603589135128984795524151495302939967853805360449157) (13569932757275059259881882643582465762740541805749101884397392012942851615149307151042017920774884015) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13569932757275059259881882643582465762740541805749101884397392012942851615149307151042017920774884015 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13569932757275059259881882643582465762740541805749101884397392012942851615149307151042017920774884015 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4533434116820844252422992226436683339934308872002603589135128984795524151495302939967853805360449157 : Int) * 13569932757275059259881882643582465762740541805749101884397392012942851615149307151042017920774884015 = (4533434116820844252422992226436683339934308872002603589135128984795524151495302939967853805360449157 : Int) * 13569932757275059259881882643582465762740541805749101884397392012942851615149307151042017920774884015 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH2)) = q11EdgeS005G034082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082E2LogY ^ 2) 1 4 q11EdgeS005G034082E2LogH2 q11EdgeS005G034082E2LogH1 q11EdgeS005G034082E2LogH2_exact hBridge32
theorem q11EdgeS005G034082E2LogH0_exact : hsum (q11EdgeS005G034082E2LogY ^ 2) 0 6 = q11EdgeS005G034082E2LogH0 := by
  have hBridge1 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge8 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082E2LogH0 = N3.frac (24838047843751909285040849518446881001325518790162165433852727545023463437935601678827903941954406649356917129082067592832476) (24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005) := by simp only [q11EdgeS005G034082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082E2LogH1 = N3.frac (4533434116820844252422992226436683339934308872002603589135128984795524151495302939967853805360449157) (13569932757275059259881882643582465762740541805749101884397392012942851615149307151042017920774884015) := by simp only [q11EdgeS005G034082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13569932757275059259881882643582465762740541805749101884397392012942851615149307151042017920774884015 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20402144320548608550009 : Int) * (4533434116820844252422992226436683339934308872002603589135128984795524151495302939967853805360449157 : Int) * (24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005 : Int) = (30830592373025894913188937324049444064585965456673991425621926086907203909188858365149809230898344123455609054539578797471 : Int) * 5484305124079410444641401 * 13569932757275059259881882643582465762740541805749101884397392012942851615149307151042017920774884015 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH1) = N3.frac (30830592373025894913188937324049444064585965456673991425621926086907203909188858365149809230898344123455609054539578797471) (24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005 + (30830592373025894913188937324049444064585965456673991425621926086907203909188858365149809230898344123455609054539578797471 : Int) * 1) * (24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005 : Int) = (24838047843751909285040849518446881001325518790162165433852727545023463437935601678827903941954406649356917129082067592832476 : Int) * 1 * 24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH1)) = N3.frac (24838047843751909285040849518446881001325518790162165433852727545023463437935601678827903941954406649356917129082067592832476) (24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24838047843751909285040849518446881001325518790162165433852727545023463437935601678827903941954406649356917129082067592832476 : Int) * 24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005 = (24838047843751909285040849518446881001325518790162165433852727545023463437935601678827903941954406649356917129082067592832476 : Int) * 24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082E2LogY ^ 2) * q11EdgeS005G034082E2LogH1)) = q11EdgeS005G034082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082E2LogY ^ 2) 0 5 q11EdgeS005G034082E2LogH1 q11EdgeS005G034082E2LogH0 q11EdgeS005G034082E2LogH1_exact hBridge32
theorem q11EdgeS005G034082E2LogP0_exact : (q11EdgeS005G034082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082E2LogP0 := by
  have hBridge1 : q11EdgeS005G034082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082E2LogP1_exact : (q11EdgeS005G034082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082E2LogP1 := by
  have hBridge1 : q11EdgeS005G034082E2LogP1 = N3.frac (20402144320548608550009) (5484305124079410444641401) := by simp only [q11EdgeS005G034082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge10 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (20402144320548608550009 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 1 * 5484305124079410444641401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E2LogP0 * (q11EdgeS005G034082E2LogY ^ 2)) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20402144320548608550009 : Int) * 5484305124079410444641401 = (20402144320548608550009 : Int) * 5484305124079410444641401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082E2LogP0 * (q11EdgeS005G034082E2LogY ^ 2)) = q11EdgeS005G034082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E2LogY ^ 2) 0 q11EdgeS005G034082E2LogP0 q11EdgeS005G034082E2LogP1 q11EdgeS005G034082E2LogP0_exact hBridge19
theorem q11EdgeS005G034082E2LogP2_exact : (q11EdgeS005G034082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082E2LogP2 := by
  have hBridge1 : q11EdgeS005G034082E2LogP2 = N3.frac (416247492876493844025240081938902977453900081) (30077602694003677592898213712395593012795483242801) := by simp only [q11EdgeS005G034082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082E2LogP1 = N3.frac (20402144320548608550009) (5484305124079410444641401) := by simp only [q11EdgeS005G034082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge10 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge9.trans hBridge8
  have hInt11 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (30077602694003677592898213712395593012795483242801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20402144320548608550009 : Int) * (20402144320548608550009 : Int) * (30077602694003677592898213712395593012795483242801 : Int) = (416247492876493844025240081938902977453900081 : Int) * 5484305124079410444641401 * 5484305124079410444641401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E2LogP1 * (q11EdgeS005G034082E2LogY ^ 2)) = N3.frac (416247492876493844025240081938902977453900081) (30077602694003677592898213712395593012795483242801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30077602694003677592898213712395593012795483242801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (30077602694003677592898213712395593012795483242801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (416247492876493844025240081938902977453900081 : Int) * 30077602694003677592898213712395593012795483242801 = (416247492876493844025240081938902977453900081 : Int) * 30077602694003677592898213712395593012795483242801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082E2LogP1 * (q11EdgeS005G034082E2LogY ^ 2)) = q11EdgeS005G034082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E2LogY ^ 2) 1 q11EdgeS005G034082E2LogP1 q11EdgeS005G034082E2LogP2 q11EdgeS005G034082E2LogP1_exact hBridge19
theorem q11EdgeS005G034082E2LogP3_exact : (q11EdgeS005G034082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082E2LogP3 := by
  have hBridge1 : q11EdgeS005G034082E2LogP3 = N3.frac (8492341422732756274906372718656625537842785511210806862079377650729) (164954750574749048901253892094159764284563595830683293171829422961059804201) := by simp only [q11EdgeS005G034082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082E2LogP2 = N3.frac (416247492876493844025240081938902977453900081) (30077602694003677592898213712395593012795483242801) := by simp only [q11EdgeS005G034082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge10 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge9.trans hBridge8
  have hInt11 : (30077602694003677592898213712395593012795483242801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (164954750574749048901253892094159764284563595830683293171829422961059804201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (416247492876493844025240081938902977453900081 : Int) * (20402144320548608550009 : Int) * (164954750574749048901253892094159764284563595830683293171829422961059804201 : Int) = (8492341422732756274906372718656625537842785511210806862079377650729 : Int) * 30077602694003677592898213712395593012795483242801 * 5484305124079410444641401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E2LogP2 * (q11EdgeS005G034082E2LogY ^ 2)) = N3.frac (8492341422732756274906372718656625537842785511210806862079377650729) (164954750574749048901253892094159764284563595830683293171829422961059804201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164954750574749048901253892094159764284563595830683293171829422961059804201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (164954750574749048901253892094159764284563595830683293171829422961059804201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8492341422732756274906372718656625537842785511210806862079377650729 : Int) * 164954750574749048901253892094159764284563595830683293171829422961059804201 = (8492341422732756274906372718656625537842785511210806862079377650729 : Int) * 164954750574749048901253892094159764284563595830683293171829422961059804201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082E2LogP2 * (q11EdgeS005G034082E2LogY ^ 2)) = q11EdgeS005G034082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E2LogY ^ 2) 2 q11EdgeS005G034082E2LogP2 q11EdgeS005G034082E2LogP3 q11EdgeS005G034082E2LogP2_exact hBridge19
theorem q11EdgeS005G034082E2LogP4_exact : (q11EdgeS005G034082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082E2LogP4 := by
  have hBridge1 : q11EdgeS005G034082E2LogP4 = N3.frac (173261975325966793426132196224027612076682058109204669860896752692491925828907557531806561) (904662183818337283992125509572164384182702787049940125626492800862856774343287143402801194718325601) := by simp only [q11EdgeS005G034082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082E2LogP3 = N3.frac (8492341422732756274906372718656625537842785511210806862079377650729) (164954750574749048901253892094159764284563595830683293171829422961059804201) := by simp only [q11EdgeS005G034082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge10 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge9.trans hBridge8
  have hInt11 : (164954750574749048901253892094159764284563595830683293171829422961059804201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (904662183818337283992125509572164384182702787049940125626492800862856774343287143402801194718325601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8492341422732756274906372718656625537842785511210806862079377650729 : Int) * (20402144320548608550009 : Int) * (904662183818337283992125509572164384182702787049940125626492800862856774343287143402801194718325601 : Int) = (173261975325966793426132196224027612076682058109204669860896752692491925828907557531806561 : Int) * 164954750574749048901253892094159764284563595830683293171829422961059804201 * 5484305124079410444641401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E2LogP3 * (q11EdgeS005G034082E2LogY ^ 2)) = N3.frac (173261975325966793426132196224027612076682058109204669860896752692491925828907557531806561) (904662183818337283992125509572164384182702787049940125626492800862856774343287143402801194718325601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (904662183818337283992125509572164384182702787049940125626492800862856774343287143402801194718325601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (904662183818337283992125509572164384182702787049940125626492800862856774343287143402801194718325601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (173261975325966793426132196224027612076682058109204669860896752692491925828907557531806561 : Int) * 904662183818337283992125509572164384182702787049940125626492800862856774343287143402801194718325601 = (173261975325966793426132196224027612076682058109204669860896752692491925828907557531806561 : Int) * 904662183818337283992125509572164384182702787049940125626492800862856774343287143402801194718325601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082E2LogP3 * (q11EdgeS005G034082E2LogY ^ 2)) = q11EdgeS005G034082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E2LogY ^ 2) 3 q11EdgeS005G034082E2LogP3 q11EdgeS005G034082E2LogP4 q11EdgeS005G034082E2LogP3_exact hBridge19
theorem q11EdgeS005G034082E2LogP5_exact : (q11EdgeS005G034082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082E2LogP5 := by
  have hBridge1 : q11EdgeS005G034082E2LogP5 = N3.frac (3534915825863706564062850104428764010673056709485987276138966527160166962419192278792557398398909664328482809049) (4961443450275776678025532116224566311452186564941098288485421123787311246805282564092550826544701661046692304005505602807001) := by simp only [q11EdgeS005G034082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082E2LogP4 = N3.frac (173261975325966793426132196224027612076682058109204669860896752692491925828907557531806561) (904662183818337283992125509572164384182702787049940125626492800862856774343287143402801194718325601) := by simp only [q11EdgeS005G034082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge10 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge9.trans hBridge8
  have hInt11 : (904662183818337283992125509572164384182702787049940125626492800862856774343287143402801194718325601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4961443450275776678025532116224566311452186564941098288485421123787311246805282564092550826544701661046692304005505602807001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (173261975325966793426132196224027612076682058109204669860896752692491925828907557531806561 : Int) * (20402144320548608550009 : Int) * (4961443450275776678025532116224566311452186564941098288485421123787311246805282564092550826544701661046692304005505602807001 : Int) = (3534915825863706564062850104428764010673056709485987276138966527160166962419192278792557398398909664328482809049 : Int) * 904662183818337283992125509572164384182702787049940125626492800862856774343287143402801194718325601 * 5484305124079410444641401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E2LogP4 * (q11EdgeS005G034082E2LogY ^ 2)) = N3.frac (3534915825863706564062850104428764010673056709485987276138966527160166962419192278792557398398909664328482809049) (4961443450275776678025532116224566311452186564941098288485421123787311246805282564092550826544701661046692304005505602807001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4961443450275776678025532116224566311452186564941098288485421123787311246805282564092550826544701661046692304005505602807001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4961443450275776678025532116224566311452186564941098288485421123787311246805282564092550826544701661046692304005505602807001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3534915825863706564062850104428764010673056709485987276138966527160166962419192278792557398398909664328482809049 : Int) * 4961443450275776678025532116224566311452186564941098288485421123787311246805282564092550826544701661046692304005505602807001 = (3534915825863706564062850104428764010673056709485987276138966527160166962419192278792557398398909664328482809049 : Int) * 4961443450275776678025532116224566311452186564941098288485421123787311246805282564092550826544701661046692304005505602807001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082E2LogP4 * (q11EdgeS005G034082E2LogY ^ 2)) = q11EdgeS005G034082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E2LogY ^ 2) 4 q11EdgeS005G034082E2LogP4 q11EdgeS005G034082E2LogP5 q11EdgeS005G034082E2LogP4_exact hBridge19
theorem q11EdgeS005G034082E2LogP6_exact : (q11EdgeS005G034082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082E2LogP6 := by
  have hBridge1 : q11EdgeS005G034082E2LogP6 = N3.frac (72119862840262615015772548179251490168708301775604814467025823698037348033021502723510570454919645297908993325970525816231255114231441) (27210069737177671678824690126734138542322913398488837578352776632360642119336806738413941199221745494849693743556613632374614036217950894864457248401) := by simp only [q11EdgeS005G034082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082E2LogP5 = N3.frac (3534915825863706564062850104428764010673056709485987276138966527160166962419192278792557398398909664328482809049) (4961443450275776678025532116224566311452186564941098288485421123787311246805282564092550826544701661046692304005505602807001) := by simp only [q11EdgeS005G034082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge10 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge9.trans hBridge8
  have hInt11 : (4961443450275776678025532116224566311452186564941098288485421123787311246805282564092550826544701661046692304005505602807001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (27210069737177671678824690126734138542322913398488837578352776632360642119336806738413941199221745494849693743556613632374614036217950894864457248401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3534915825863706564062850104428764010673056709485987276138966527160166962419192278792557398398909664328482809049 : Int) * (20402144320548608550009 : Int) * (27210069737177671678824690126734138542322913398488837578352776632360642119336806738413941199221745494849693743556613632374614036217950894864457248401 : Int) = (72119862840262615015772548179251490168708301775604814467025823698037348033021502723510570454919645297908993325970525816231255114231441 : Int) * 4961443450275776678025532116224566311452186564941098288485421123787311246805282564092550826544701661046692304005505602807001 * 5484305124079410444641401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082E2LogP5 * (q11EdgeS005G034082E2LogY ^ 2)) = N3.frac (72119862840262615015772548179251490168708301775604814467025823698037348033021502723510570454919645297908993325970525816231255114231441) (27210069737177671678824690126734138542322913398488837578352776632360642119336806738413941199221745494849693743556613632374614036217950894864457248401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27210069737177671678824690126734138542322913398488837578352776632360642119336806738413941199221745494849693743556613632374614036217950894864457248401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (27210069737177671678824690126734138542322913398488837578352776632360642119336806738413941199221745494849693743556613632374614036217950894864457248401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (72119862840262615015772548179251490168708301775604814467025823698037348033021502723510570454919645297908993325970525816231255114231441 : Int) * 27210069737177671678824690126734138542322913398488837578352776632360642119336806738413941199221745494849693743556613632374614036217950894864457248401 = (72119862840262615015772548179251490168708301775604814467025823698037348033021502723510570454919645297908993325970525816231255114231441 : Int) * 27210069737177671678824690126734138542322913398488837578352776632360642119336806738413941199221745494849693743556613632374614036217950894864457248401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082E2LogP5 * (q11EdgeS005G034082E2LogY ^ 2)) = q11EdgeS005G034082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E2LogY ^ 2) 5 q11EdgeS005G034082E2LogP5 q11EdgeS005G034082E2LogP6 q11EdgeS005G034082E2LogP5_exact hBridge19
def q11EdgeS005G034082E2LogPositive : QI := ⟨((1658537592319 : Rat) / 1099511627776), ((1658537592321 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082E2LogPositive_exact : logPos q11EdgeS005G034082E2LogArgument q11EdgeS005G034082E2LogK = q11EdgeS005G034082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082E2LogArgument q11EdgeS005G034082E2LogK q11EdgeS005G034082E2LogDown q11EdgeS005G034082E2LogUp q11EdgeS005G034082E2LogY q11EdgeS005G034082E2LogH0 q11EdgeS005G034082E2LogP6 q11EdgeS005G034082E2LogPositive
    q11EdgeS005G034082E2LogDown_exact q11EdgeS005G034082E2LogUp_exact q11EdgeS005G034082E2LogY_exact q11EdgeS005G034082E2LogH0_exact q11EdgeS005G034082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082E2LogDown = N3.frac (1242347702773) (1099511627776) := by simp only [q11EdgeS005G034082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082E2LogUp = N3.frac (621173851387) (549755813888) := by simp only [q11EdgeS005G034082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082E2LogY = N3.frac (142836074997) (2341859330549) := by simp only [q11EdgeS005G034082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082E2LogH0 = N3.frac (24838047843751909285040849518446881001325518790162165433852727545023463437935601678827903941954406649356917129082067592832476) (24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005) := by simp only [q11EdgeS005G034082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082E2LogP6 = N3.frac (72119862840262615015772548179251490168708301775604814467025823698037348033021502723510570454919645297908993325970525816231255114231441) (27210069737177671678824690126734138542322913398488837578352776632360642119336806738413941199221745494849693743556613632374614036217950894864457248401) := by simp only [q11EdgeS005G034082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1242347702773 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2341859330549 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2341859330549 ≤ (142836074997 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G034082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (142836074997 : Int) * (24838047843751909285040849518446881001325518790162165433852727545023463437935601678827903941954406649356917129082067592832476 : Int) * (58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745 : Int) = (3547769264589221852500035432025470029666066258321535767701709234273979117745657056253381594509311562922180096870280136457642801593202572 : Int) * 2341859330549 * 24807217251378883390127660581122831557260932824705491442427105618936556234026412820462754132723508305233461520027528014035005 := by decide +kernel
  have hBridge21 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogH0) = N3.frac (3547769264589221852500035432025470029666066258321535767701709234273979117745657056253381594509311562922180096870280136457642801593202572) (58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3547769264589221852500035432025470029666066258321535767701709234273979117745657056253381594509311562922180096870280136457642801593202572 : Int) * (58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745 : Int) = (7095538529178443705000070864050940059332132516643071535403418468547958235491314112506763189018623125844360193740560272915285603186405144 : Int) * 1 * 58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogH0)) = N3.frac (7095538529178443705000070864050940059332132516643071535403418468547958235491314112506763189018623125844360193740560272915285603186405144) (58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (27210069737177671678824690126734138542322913398488837578352776632360642119336806738413941199221745494849693743556613632374614036217950894864457248401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (63722155698898506574442905759325979654428556674768371639490427818415424043125866796277464498858087144371960517663164883394260820039629322503833333834596460702149 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (142836074997 : Int) * (72119862840262615015772548179251490168708301775604814467025823698037348033021502723510570454919645297908993325970525816231255114231441 : Int) * (63722155698898506574442905759325979654428556674768371639490427818415424043125866796277464498858087144371960517663164883394260820039629322503833333834596460702149 : Int) = (10301318137425104309568226029625361649061627175036797544246371137268562525351649795528995596621154863380767377989098493298732195391801908691380677 : Int) * 2341859330549 * 27210069737177671678824690126734138542322913398488837578352776632360642119336806738413941199221745494849693743556613632374614036217950894864457248401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogP6) = N3.frac (10301318137425104309568226029625361649061627175036797544246371137268562525351649795528995596621154863380767377989098493298732195391801908691380677) (63722155698898506574442905759325979654428556674768371639490427818415424043125866796277464498858087144371960517663164883394260820039629322503833333834596460702149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2341859330549 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (142836074997 : Int) * (142836074997 : Int) * (5484305124079410444641401 : Int) = (20402144320548608550009 : Int) * 2341859330549 * 2341859330549 := by decide +kernel
  have hBridge36 : (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) = N3.frac (20402144320548608550009) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G034082E2LogY ^ 2) = (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogY) := pow_two q11EdgeS005G034082E2LogY
  have hBridge38 : (q11EdgeS005G034082E2LogY ^ 2) = N3.frac (20402144320548608550009) (5484305124079410444641401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5484305124079410444641401 - (20402144320548608550009 : Int) * 1) * (5484305124079410444641401 : Int) = (5463902979758861836091392 : Int) * 1 * 5484305124079410444641401 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G034082E2LogY ^ 2)) = N3.frac (5463902979758861836091392) (5484305124079410444641401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (63722155698898506574442905759325979654428556674768371639490427818415424043125866796277464498858087144371960517663164883394260820039629322503833333834596460702149 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5484305124079410444641401 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (63485103130237198833220867081113082713060091797512107399670735049481789544944042491654053274882593836604656035333398108170748717301602151454908104083407223390208 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5463902979758861836091392 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (10301318137425104309568226029625361649061627175036797544246371137268562525351649795528995596621154863380767377989098493298732195391801908691380677 : Int) * 5484305124079410444641401 * (63485103130237198833220867081113082713060091797512107399670735049481789544944042491654053274882593836604656035333398108170748717301602151454908104083407223390208 : Int) = (10301318137425104309568226029625361649061627175036797544246371137268562525351649795528995596621154863380767377989098493298732195391801908691380677 : Int) * 63722155698898506574442905759325979654428556674768371639490427818415424043125866796277464498858087144371960517663164883394260820039629322503833333834596460702149 * (5463902979758861836091392 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogP6) / ((1 : Rat) - (q11EdgeS005G034082E2LogY ^ 2))) = N3.frac (10301318137425104309568226029625361649061627175036797544246371137268562525351649795528995596621154863380767377989098493298732195391801908691380677) (63485103130237198833220867081113082713060091797512107399670735049481789544944042491654053274882593836604656035333398108170748717301602151454908104083407223390208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (63485103130237198833220867081113082713060091797512107399670735049481789544944042491654053274882593836604656035333398108170748717301602151454908104083407223390208 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (31742551565118599416610433540556541356530045898756053699835367524740894772472021245827026637441296918302328017666699054085374358650801075727454052041703611695104 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (10301318137425104309568226029625361649061627175036797544246371137268562525351649795528995596621154863380767377989098493298732195391801908691380677 : Int) * (31742551565118599416610433540556541356530045898756053699835367524740894772472021245827026637441296918302328017666699054085374358650801075727454052041703611695104 : Int) = (10301318137425104309568226029625361649061627175036797544246371137268562525351649795528995596621154863380767377989098493298732195391801908691380677 : Int) * 1 * 63485103130237198833220867081113082713060091797512107399670735049481789544944042491654053274882593836604656035333398108170748717301602151454908104083407223390208 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogP6) / ((1 : Rat) - (q11EdgeS005G034082E2LogY ^ 2)))) = N3.frac (10301318137425104309568226029625361649061627175036797544246371137268562525351649795528995596621154863380767377989098493298732195391801908691380677) (31742551565118599416610433540556541356530045898756053699835367524740894772472021245827026637441296918302328017666699054085374358650801075727454052041703611695104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G034082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G034082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G034082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G034082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((621173851387 : Int) * 1099511627776 - (1242347702773 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G034082E2LogUp - q11EdgeS005G034082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1242347702773 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1242347702773 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1242347702773 : Int) = (1 : Int) * 1099511627776 * (1242347702773 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G034082E2LogUp - q11EdgeS005G034082E2LogDown) / q11EdgeS005G034082E2LogDown) = N3.frac (1) (1242347702773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (31742551565118599416610433540556541356530045898756053699835367524740894772472021245827026637441296918302328017666699054085374358650801075727454052041703611695104 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((7095538529178443705000070864050940059332132516643071535403418468547958235491314112506763189018623125844360193740560272915285603186405144 : Int) * 31742551565118599416610433540556541356530045898756053699835367524740894772472021245827026637441296918302328017666699054085374358650801075727454052041703611695104 - (10301318137425104309568226029625361649061627175036797544246371137268562525351649795528995596621154863380767377989098493298732195391801908691380677 : Int) * 58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745) * (158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520 : Int) = (19384667056285903682730939478556806099393074300925214777503317923051992538519701541819492509078027374614715413110265426110773587050284980520623348821504704556839 : Int) * 58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745 * 31742551565118599416610433540556541356530045898756053699835367524740894772472021245827026637441296918302328017666699054085374358650801075727454052041703611695104 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogP6) / ((1 : Rat) - (q11EdgeS005G034082E2LogY ^ 2))))) = N3.frac (19384667056285903682730939478556806099393074300925214777503317923051992538519701541819492509078027374614715413110265426110773587050284980520623348821504704556839) (158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G034082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (15136028082427310665421692629125853231682799291017557954709705126162001978145609496034158056946419200087703713258122946779906443906212365974165941258289152000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((19384667056285903682730939478556806099393074300925214777503317923051992538519701541819492509078027374614715413110265426110773587050284980520623348821504704556839 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520) * (15136028082427310665421692629125853231682799291017557954709705126162001978145609496034158056946419200087703713258122946779906443906212365974165941258289152000000000000000000000 : Int) = (22831656290787913110028908624368160037983828256942195007282212830256570059460303340675662310509807932365978884014372638762312048783298522589220331800037649946310431332723073143 : Int) * 158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogP6) / ((1 : Rat) - (q11EdgeS005G034082E2LogY ^ 2))))) + ((q11EdgeS005G034082E2LogK : Rat) * L2.lo)) = N3.frac (22831656290787913110028908624368160037983828256942195007282212830256570059460303340675662310509807932365978884014372638762312048783298522589220331800037649946310431332723073143) (15136028082427310665421692629125853231682799291017557954709705126162001978145609496034158056946419200087703713258122946779906443906212365974165941258289152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (31742551565118599416610433540556541356530045898756053699835367524740894772472021245827026637441296918302328017666699054085374358650801075727454052041703611695104 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((7095538529178443705000070864050940059332132516643071535403418468547958235491314112506763189018623125844360193740560272915285603186405144 : Int) * 31742551565118599416610433540556541356530045898756053699835367524740894772472021245827026637441296918302328017666699054085374358650801075727454052041703611695104 + (10301318137425104309568226029625361649061627175036797544246371137268562525351649795528995596621154863380767377989098493298732195391801908691380677 : Int) * 58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745) * (158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520 : Int) = (19384667056286006695912313729599901781653370554541705393775068291027435002231074227444746025575982664570681624658899233784553478035217967842577266840591618363609 : Int) * 58095013185097755703159498804155810617426379304976061757446389940494479879520587702512816321648658253808675748445618710999360285551867745 * 31742551565118599416610433540556541356530045898756053699835367524740894772472021245827026637441296918302328017666699054085374358650801075727454052041703611695104 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogP6) / ((1 : Rat) - (q11EdgeS005G034082E2LogY ^ 2))))) = N3.frac (19384667056286006695912313729599901781653370554541705393775068291027435002231074227444746025575982664570681624658899233784553478035217967842577266840591618363609) (158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1242347702773 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((19384667056286006695912313729599901781653370554541705393775068291027435002231074227444746025575982664570681624658899233784553478035217967842577266840591618363609 : Int) * 1242347702773 + (1 : Int) * 158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520) * (158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520 : Int) = (19384667056413758980937943761117632357645997916072695917577980749426722569216130062146094349078570734009317658708122263432242312696710666929100911398155659333849 : Int) * 158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520 * 1242347702773 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogP6) / ((1 : Rat) - (q11EdgeS005G034082E2LogY ^ 2))))) + ((q11EdgeS005G034082E2LogUp - q11EdgeS005G034082E2LogDown) / q11EdgeS005G034082E2LogDown)) = N3.frac (19384667056413758980937943761117632357645997916072695917577980749426722569216130062146094349078570734009317658708122263432242312696710666929100911398155659333849) (158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G034082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (15136028082427310665421692629125853231682799291017557954709705126162001978145609496034158056946419200087703713258122946779906443906212365974165941258289152000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((19384667056413758980937943761117632357645997916072695917577980749426722569216130062146094349078570734009317658708122263432242312696710666929100911398155659333849 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520) * (15136028082427310665421692629125853231682799291017557954709705126162001978145609496034158056946419200087703713258122946779906443906212365974165941258289152000000000000000000000 : Int) = (22831656290800106341470828885580700879317124837309573867149305276141493094862103705701565133741053313897968221169931206429747886130624102895209721807357955344706402680571682697 : Int) * 158712757825592997083052167702782706782650229493780268499176837623704473862360106229135133187206484591511640088333495270426871793254005378637270260208518058475520 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogP6) / ((1 : Rat) - (q11EdgeS005G034082E2LogY ^ 2))))) + ((q11EdgeS005G034082E2LogUp - q11EdgeS005G034082E2LogDown) / q11EdgeS005G034082E2LogDown)) + ((q11EdgeS005G034082E2LogK : Rat) * L2.hi)) = N3.frac (22831656290800106341470828885580700879317124837309573867149305276141493094862103705701565133741053313897968221169931206429747886130624102895209721807357955344706402680571682697) (15136028082427310665421692629125853231682799291017557954709705126162001978145609496034158056946419200087703713258122946779906443906212365974165941258289152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15136028082427310665421692629125853231682799291017557954709705126162001978145609496034158056946419200087703713258122946779906443906212365974165941258289152000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1658537592319 : Int) * 15136028082427310665421692629125853231682799291017557954709705126162001978145609496034158056946419200087703713258122946779906443906212365974165941258289152000000000000000000000 ≤ (22831656290787913110028908624368160037983828256942195007282212830256570059460303340675662310509807932365978884014372638762312048783298522589220331800037649946310431332723073143 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (22831656290787913110028908624368160037983828256942195007282212830256570059460303340675662310509807932365978884014372638762312048783298522589220331800037649946310431332723073143 : Int) * 1099511627776 < ((1658537592319 : Int)+1) * 15136028082427310665421692629125853231682799291017557954709705126162001978145609496034158056946419200087703713258122946779906443906212365974165941258289152000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogP6) / ((1 : Rat) - (q11EdgeS005G034082E2LogY ^ 2))))) + ((q11EdgeS005G034082E2LogK : Rat) * L2.lo))) = N3.frac (1658537592319) 1099511627776 := root129_rdn_cert (1658537592319 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15136028082427310665421692629125853231682799291017557954709705126162001978145609496034158056946419200087703713258122946779906443906212365974165941258289152000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1658537592321 : Int)-1) * 15136028082427310665421692629125853231682799291017557954709705126162001978145609496034158056946419200087703713258122946779906443906212365974165941258289152000000000000000000000 < (22831656290800106341470828885580700879317124837309573867149305276141493094862103705701565133741053313897968221169931206429747886130624102895209721807357955344706402680571682697 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (22831656290800106341470828885580700879317124837309573867149305276141493094862103705701565133741053313897968221169931206429747886130624102895209721807357955344706402680571682697 : Int) * 1099511627776 ≤ (1658537592321 : Int) * 15136028082427310665421692629125853231682799291017557954709705126162001978145609496034158056946419200087703713258122946779906443906212365974165941258289152000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogP6) / ((1 : Rat) - (q11EdgeS005G034082E2LogY ^ 2))))) + ((q11EdgeS005G034082E2LogUp - q11EdgeS005G034082E2LogDown) / q11EdgeS005G034082E2LogDown)) + ((q11EdgeS005G034082E2LogK : Rat) * L2.hi))) = N3.frac (1658537592321) 1099511627776 := root129_rup_cert (1658537592321 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G034082E2LogPositive.lo = N3.frac (1658537592319) (1099511627776) := by simp only [q11EdgeS005G034082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G034082E2LogPositive.hi = N3.frac (1658537592321) (1099511627776) := by simp only [q11EdgeS005G034082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1658537592319 : Int) * 1099511627776 = (1658537592319 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogP6) / ((1 : Rat) - (q11EdgeS005G034082E2LogY ^ 2))))) + ((q11EdgeS005G034082E2LogK : Rat) * L2.lo))) = q11EdgeS005G034082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1658537592321 : Int) * 1099511627776 = (1658537592321 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082E2LogY * q11EdgeS005G034082E2LogP6) / ((1 : Rat) - (q11EdgeS005G034082E2LogY ^ 2))))) + ((q11EdgeS005G034082E2LogUp - q11EdgeS005G034082E2LogDown) / q11EdgeS005G034082E2LogDown)) + ((q11EdgeS005G034082E2LogK : Rat) * L2.hi))) = q11EdgeS005G034082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G034082E2LogValue : QI := ⟨((1658537592319 : Rat) / 1099511627776), ((1658537592321 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082E2LogValue_exact : logI q11EdgeS005G034082E2LogArgument = q11EdgeS005G034082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082E2LogArgument q11EdgeS005G034082E2LogK q11EdgeS005G034082E2LogPositive q11EdgeS005G034082E2LogValue q11EdgeS005G034082E2LogK_exact q11EdgeS005G034082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082E2LogArgument = N3.frac (344438820438409899412926620897103267623420328161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 76209439451589562229298702971681882604025000000 < (344438820438409899412926620897103267623420328161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082E2LogPositive.lo = N3.frac (1658537592319) (1099511627776) := by simp only [q11EdgeS005G034082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082E2LogPositive.hi = N3.frac (1658537592321) (1099511627776) := by simp only [q11EdgeS005G034082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082E2LogValue.lo = N3.frac (1658537592319) (1099511627776) := by simp only [q11EdgeS005G034082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082E2LogValue.hi = N3.frac (1658537592321) (1099511627776) := by simp only [q11EdgeS005G034082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1658537592319 : Int) * 1099511627776 = (1658537592319 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082E2LogPositive.lo = q11EdgeS005G034082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1658537592321 : Int) * 1099511627776 = (1658537592321 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082E2LogPositive.hi = q11EdgeS005G034082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082E2AtanMagnitude : Rat := ((580802442064812348015631 : Rat) / 84305063489450000000000)
def q11EdgeS005G034082E2AtanReduced : Rat := ((84305063489450000000000 : Rat) / 580802442064812348015631)
def q11EdgeS005G034082E2AtanRatio : Rat := ((-243582188107012348015631 : Rat) / 2407514831748699392062524)
def q11EdgeS005G034082E2AtanDown : Rat := ((-111243945255 : Rat) / 1099511627776)
def q11EdgeS005G034082E2AtanUp : Rat := ((-55621972627 : Rat) / 549755813888)
def q11EdgeS005G034082E2AtanIndex : Nat := 1
theorem q11EdgeS005G034082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082E2AtanArgument = q11EdgeS005G034082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082E2AtanArgument = N3.frac (-580802442064812348015631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-580802442064812348015631 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G034082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G034082E2AtanArgument) = N3.frac (580802442064812348015631) (84305063489450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-580802442064812348015631) (84305063489450000000000))
  have hBridge8 : q11EdgeS005G034082E2AtanMagnitude = N3.frac (580802442064812348015631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (580802442064812348015631 : Int) * 84305063489450000000000 = (580802442064812348015631 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G034082E2AtanArgument) = q11EdgeS005G034082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G034082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082E2AtanMagnitude = q11EdgeS005G034082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G034082E2AtanMagnitude = N3.frac (580802442064812348015631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 84305063489450000000000 < (580802442064812348015631 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (580802442064812348015631 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (580802442064812348015631 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 84305063489450000000000 * (580802442064812348015631 : Int) = (84305063489450000000000 : Int) * 1 * (580802442064812348015631 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082E2AtanMagnitude) = N3.frac (84305063489450000000000) (580802442064812348015631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082E2AtanReduced = N3.frac (84305063489450000000000) (580802442064812348015631) := by simp only [q11EdgeS005G034082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (580802442064812348015631 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (580802442064812348015631 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (84305063489450000000000 : Int) * 580802442064812348015631 = (84305063489450000000000 : Int) * 580802442064812348015631 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082E2AtanMagnitude) = q11EdgeS005G034082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082E2AtanIndex_exact : atIdx q11EdgeS005G034082E2AtanReduced = q11EdgeS005G034082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G034082E2AtanReduced = N3.frac (84305063489450000000000) (580802442064812348015631) := by simp only [q11EdgeS005G034082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (580802442064812348015631 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 580802442064812348015631 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (580802442064812348015631 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (84305063489450000000000 : Int) * 8 < (3 : Int) * 580802442064812348015631 := by decide +kernel
  have hBridge25 : q11EdgeS005G034082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G034082E2AtanIndex]
theorem q11EdgeS005G034082E2AtanRatio_exact : (q11EdgeS005G034082E2AtanReduced - (q11EdgeS005G034082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082E2AtanReduced * ((q11EdgeS005G034082E2AtanIndex : Rat) / 4)) = q11EdgeS005G034082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G034082E2AtanReduced = N3.frac (84305063489450000000000) (580802442064812348015631) := by simp only [q11EdgeS005G034082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G034082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G034082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G034082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (580802442064812348015631 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2323209768259249392062524 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((84305063489450000000000 : Int) * 4 - (1 : Int) * 580802442064812348015631) * (2323209768259249392062524 : Int) = (-243582188107012348015631 : Int) * 580802442064812348015631 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082E2AtanReduced - ((q11EdgeS005G034082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-243582188107012348015631) (2323209768259249392062524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (580802442064812348015631 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (580802442064812348015631 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84305063489450000000000 : Int) * (1 : Int) * (580802442064812348015631 : Int) = (21076265872362500000000 : Int) * 580802442064812348015631 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082E2AtanReduced * ((q11EdgeS005G034082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (21076265872362500000000) (580802442064812348015631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (580802442064812348015631 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (580802442064812348015631 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 580802442064812348015631 + (21076265872362500000000 : Int) * 1) * (580802442064812348015631 : Int) = (601878707937174848015631 : Int) * 1 * 580802442064812348015631 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082E2AtanReduced * ((q11EdgeS005G034082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (601878707937174848015631) (580802442064812348015631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2323209768259249392062524 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (580802442064812348015631 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2407514831748699392062524 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (601878707937174848015631 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-243582188107012348015631 : Int) * 580802442064812348015631 * (2407514831748699392062524 : Int) = (-243582188107012348015631 : Int) * 2323209768259249392062524 * (601878707937174848015631 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082E2AtanReduced - ((q11EdgeS005G034082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082E2AtanReduced * ((q11EdgeS005G034082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-243582188107012348015631) (2407514831748699392062524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082E2AtanRatio = N3.frac (-243582188107012348015631) (2407514831748699392062524) := by simp only [q11EdgeS005G034082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2407514831748699392062524 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2407514831748699392062524 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-243582188107012348015631 : Int) * 2407514831748699392062524 = (-243582188107012348015631 : Int) * 2407514831748699392062524 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082E2AtanReduced - ((q11EdgeS005G034082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082E2AtanReduced * ((q11EdgeS005G034082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082E2AtanDown_exact : rdn q11EdgeS005G034082E2AtanRatio = q11EdgeS005G034082E2AtanDown := by
  have hBridge1 : q11EdgeS005G034082E2AtanRatio = N3.frac (-243582188107012348015631) (2407514831748699392062524) := by simp only [q11EdgeS005G034082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2407514831748699392062524 : Nat) := by decide +kernel
  have hInt3 : (-111243945255 : Int) * 2407514831748699392062524 ≤ (-243582188107012348015631 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-243582188107012348015631 : Int) * 1099511627776 < ((-111243945255 : Int)+1) * 2407514831748699392062524 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082E2AtanRatio) = N3.frac (-111243945255) 1099511627776 := root129_rdn_cert (-111243945255 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-111243945255 : Int) * 1099511627776 = (-111243945255 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082E2AtanRatio) = q11EdgeS005G034082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082E2AtanUp_exact : rup q11EdgeS005G034082E2AtanRatio = q11EdgeS005G034082E2AtanUp := by
  have hBridge1 : q11EdgeS005G034082E2AtanRatio = N3.frac (-243582188107012348015631) (2407514831748699392062524) := by simp only [q11EdgeS005G034082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2407514831748699392062524 : Nat) := by decide +kernel
  have hInt3 : ((-111243945254 : Int)-1) * 2407514831748699392062524 < (-243582188107012348015631 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-243582188107012348015631 : Int) * 1099511627776 ≤ (-111243945254 : Int) * 2407514831748699392062524 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082E2AtanRatio) = N3.frac (-111243945254) 1099511627776 := root129_rup_cert (-111243945254 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082E2AtanUp = N3.frac (-55621972627) (549755813888) := by simp only [q11EdgeS005G034082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-111243945254 : Int) * 549755813888 = (-55621972627 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082E2AtanRatio) = q11EdgeS005G034082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082E2AtanH0 : Rat := ((198158922712324584556130669862184655526534073269902571931088070608833232645343512058206284809866085613529545755542378919977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G034082E2AtanH1 : Rat := ((163468161395517642958295076411667047439577876396849647565465125141252822236423680446933859883690197 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G034082E2AtanH2 : Rat := ((135060325760247278913238584244446347553463925094838493625471057833545408877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G034082E2AtanH3 : Rat := ((15949592783741025894765920695369238316622325263911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G034082E2AtanH4 : Rat := ((13186807077557843988632711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G034082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082E2AtanP1 : Rat := ((12375215355897437015025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G034082E2AtanP2 : Rat := ((153145955104839728682770884613686982075750625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G034082E2AtanP3 : Rat := ((1895214175306992094021500202258329161581124853104609194336278140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G034082E2AtanP4 : Rat := ((23453683564973585753119047050992810006730161047025554720576530358847668887465657187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G034082E2AtanP5 : Rat := ((290244385005620462351298865649663714558800258705950387746151555432764331474436311931796924584447373076181640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G034082E2AtanP6 : Rat := ((3591836770284562161499204021962410497914704723304553007322644456133326414297594881110650794733771748865318112864282800362207275390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G034082E2AtanH6_exact : hsum (-q11EdgeS005G034082E2AtanDown ^ 2) 6 0 = q11EdgeS005G034082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111243945255 : Int) * (-111243945255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2AtanDown ^ 2) = (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) := pow_two q11EdgeS005G034082E2AtanDown
  have hBridge8 : (q11EdgeS005G034082E2AtanDown ^ 2) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E2AtanDown ^ 2)) = N3.frac (-12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082E2AtanH5_exact : hsum (-q11EdgeS005G034082E2AtanDown ^ 2) 5 1 = q11EdgeS005G034082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111243945255 : Int) * (-111243945255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2AtanDown ^ 2) = (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) := pow_two q11EdgeS005G034082E2AtanDown
  have hBridge8 : (q11EdgeS005G034082E2AtanDown ^ 2) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E2AtanDown ^ 2)) = N3.frac (-12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-12375215355897437015025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH6)) = q11EdgeS005G034082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082E2AtanDown ^ 2) 5 0 q11EdgeS005G034082E2AtanH6 q11EdgeS005G034082E2AtanH5 q11EdgeS005G034082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b673be9d0fa43487 : q11EdgeS005G034082E2AtanH4 = N3.frac (13186807077557843988632711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanH4_exact : hsum (-q11EdgeS005G034082E2AtanDown ^ 2) 4 2 = q11EdgeS005G034082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111243945255 : Int) * (-111243945255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2AtanDown ^ 2) = (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) := pow_two q11EdgeS005G034082E2AtanDown
  have hBridge8 : (q11EdgeS005G034082E2AtanDown ^ 2) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E2AtanDown ^ 2)) = N3.frac (-12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E2AtanH4 = N3.frac (13186807077557843988632711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b673be9d0fa43487
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12375215355897437015025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12375215355897437015025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH5) = N3.frac (-12375215355897437015025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12375215355897437015025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13186807077557843988632711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH5)) = N3.frac (13186807077557843988632711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13186807077557843988632711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13186807077557843988632711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH5)) = q11EdgeS005G034082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082E2AtanDown ^ 2) 4 1 q11EdgeS005G034082E2AtanH5 q11EdgeS005G034082E2AtanH4 q11EdgeS005G034082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6cbca65c75921312 : q11EdgeS005G034082E2AtanH3 = N3.frac (15949592783741025894765920695369238316622325263911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanH3_exact : hsum (-q11EdgeS005G034082E2AtanDown ^ 2) 3 3 = q11EdgeS005G034082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111243945255 : Int) * (-111243945255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2AtanDown ^ 2) = (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) := pow_two q11EdgeS005G034082E2AtanDown
  have hBridge8 : (q11EdgeS005G034082E2AtanDown ^ 2) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E2AtanDown ^ 2)) = N3.frac (-12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E2AtanH3 = N3.frac (15949592783741025894765920695369238316622325263911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6cbca65c75921312
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082E2AtanH4 = N3.frac (13186807077557843988632711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b673be9d0fa43487
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12375215355897437015025 : Int) * (13186807077557843988632711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-18132175271272315067801780644267842798990386975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH4) = N3.frac (-18132175271272315067801780644267842798990386975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-18132175271272315067801780644267842798990386975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15949592783741025894765920695369238316622325263911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH4)) = N3.frac (15949592783741025894765920695369238316622325263911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15949592783741025894765920695369238316622325263911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15949592783741025894765920695369238316622325263911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH4)) = q11EdgeS005G034082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082E2AtanDown ^ 2) 3 2 q11EdgeS005G034082E2AtanH4 q11EdgeS005G034082E2AtanH3 q11EdgeS005G034082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3952eb253acd1b82 : q11EdgeS005G034082E2AtanH2 = N3.frac (135060325760247278913238584244446347553463925094838493625471057833545408877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanH2_exact : hsum (-q11EdgeS005G034082E2AtanDown ^ 2) 2 4 = q11EdgeS005G034082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111243945255 : Int) * (-111243945255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2AtanDown ^ 2) = (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) := pow_two q11EdgeS005G034082E2AtanDown
  have hBridge8 : (q11EdgeS005G034082E2AtanDown ^ 2) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E2AtanDown ^ 2)) = N3.frac (-12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E2AtanH2 = N3.frac (135060325760247278913238584244446347553463925094838493625471057833545408877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3952eb253acd1b82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082E2AtanH3 = N3.frac (15949592783741025894765920695369238316622325263911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6cbca65c75921312
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12375215355897437015025 : Int) * (15949592783741025894765920695369238316622325263911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-197379645537662892935064662551675633050466992916833229978523933197262775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH3) = N3.frac (-197379645537662892935064662551675633050466992916833229978523933197262775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-197379645537662892935064662551675633050466992916833229978523933197262775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135060325760247278913238584244446347553463925094838493625471057833545408877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH3)) = N3.frac (135060325760247278913238584244446347553463925094838493625471057833545408877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135060325760247278913238584244446347553463925094838493625471057833545408877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135060325760247278913238584244446347553463925094838493625471057833545408877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH3)) = q11EdgeS005G034082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082E2AtanDown ^ 2) 2 3 q11EdgeS005G034082E2AtanH3 q11EdgeS005G034082E2AtanH2 q11EdgeS005G034082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7a00e6dd725dc8cc : q11EdgeS005G034082E2AtanH1 = N3.frac (163468161395517642958295076411667047439577876396849647565465125141252822236423680446933859883690197) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanH1_exact : hsum (-q11EdgeS005G034082E2AtanDown ^ 2) 1 5 = q11EdgeS005G034082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111243945255 : Int) * (-111243945255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2AtanDown ^ 2) = (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) := pow_two q11EdgeS005G034082E2AtanDown
  have hBridge8 : (q11EdgeS005G034082E2AtanDown ^ 2) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E2AtanDown ^ 2)) = N3.frac (-12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E2AtanH1 = N3.frac (163468161395517642958295076411667047439577876396849647565465125141252822236423680446933859883690197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a00e6dd725dc8cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082E2AtanH2 = N3.frac (135060325760247278913238584244446347553463925094838493625471057833545408877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3952eb253acd1b82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12375215355897437015025 : Int) * (135060325760247278913238584244446347553463925094838493625471057833545408877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-334280123464144462040531654462821794943457274870871906819026220352698882895213968278073603475385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH2) = N3.frac (-334280123464144462040531654462821794943457274870871906819026220352698882895213968278073603475385) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-334280123464144462040531654462821794943457274870871906819026220352698882895213968278073603475385 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163468161395517642958295076411667047439577876396849647565465125141252822236423680446933859883690197 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH2)) = N3.frac (163468161395517642958295076411667047439577876396849647565465125141252822236423680446933859883690197) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163468161395517642958295076411667047439577876396849647565465125141252822236423680446933859883690197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163468161395517642958295076411667047439577876396849647565465125141252822236423680446933859883690197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH2)) = q11EdgeS005G034082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082E2AtanDown ^ 2) 1 4 q11EdgeS005G034082E2AtanH2 q11EdgeS005G034082E2AtanH1 q11EdgeS005G034082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6df74d2c489c6b6e : q11EdgeS005G034082E2AtanH0 = N3.frac (198158922712324584556130669862184655526534073269902571931088070608833232645343512058206284809866085613529545755542378919977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanH0_exact : hsum (-q11EdgeS005G034082E2AtanDown ^ 2) 0 6 = q11EdgeS005G034082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111243945255 : Int) * (-111243945255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082E2AtanDown ^ 2) = (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) := pow_two q11EdgeS005G034082E2AtanDown
  have hBridge8 : (q11EdgeS005G034082E2AtanDown ^ 2) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082E2AtanDown ^ 2)) = N3.frac (-12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082E2AtanH0 = N3.frac (198158922712324584556130669862184655526534073269902571931088070608833232645343512058206284809866085613529545755542378919977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6df74d2c489c6b6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082E2AtanH1 = N3.frac (163468161395517642958295076411667047439577876396849647565465125141252822236423680446933859883690197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a00e6dd725dc8cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12375215355897437015025 : Int) * (163468161395517642958295076411667047439577876396849647565465125141252822236423680446933859883690197 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-674317900367376847375106382047258796853272777947638556872699844796634249953259928276407392704527407034998486359178069975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH1) = N3.frac (-674317900367376847375106382047258796853272777947638556872699844796634249953259928276407392704527407034998486359178069975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-674317900367376847375106382047258796853272777947638556872699844796634249953259928276407392704527407034998486359178069975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198158922712324584556130669862184655526534073269902571931088070608833232645343512058206284809866085613529545755542378919977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH1)) = N3.frac (198158922712324584556130669862184655526534073269902571931088070608833232645343512058206284809866085613529545755542378919977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198158922712324584556130669862184655526534073269902571931088070608833232645343512058206284809866085613529545755542378919977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198158922712324584556130669862184655526534073269902571931088070608833232645343512058206284809866085613529545755542378919977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082E2AtanDown ^ 2)) * q11EdgeS005G034082E2AtanH1)) = q11EdgeS005G034082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082E2AtanDown ^ 2) 0 5 q11EdgeS005G034082E2AtanH1 q11EdgeS005G034082E2AtanH0 q11EdgeS005G034082E2AtanH1_exact hBridge33
theorem q11EdgeS005G034082E2AtanP0_exact : (q11EdgeS005G034082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G034082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bd53ec7491816ff6 : q11EdgeS005G034082E2AtanP1 = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanP1_exact : (q11EdgeS005G034082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G034082E2AtanP1 = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bd53ec7491816ff6
  have hBridge2 : q11EdgeS005G034082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111243945255 : Int) * (-111243945255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E2AtanDown ^ 2) = (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) := pow_two q11EdgeS005G034082E2AtanDown
  have hBridge10 : (q11EdgeS005G034082E2AtanDown ^ 2) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12375215355897437015025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082E2AtanP0 * (q11EdgeS005G034082E2AtanDown ^ 2)) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12375215355897437015025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12375215355897437015025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082E2AtanP0 * (q11EdgeS005G034082E2AtanDown ^ 2)) = q11EdgeS005G034082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E2AtanDown ^ 2) 0 q11EdgeS005G034082E2AtanP0 q11EdgeS005G034082E2AtanP1 q11EdgeS005G034082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_16b50e1f83744ec8 : q11EdgeS005G034082E2AtanP2 = N3.frac (153145955104839728682770884613686982075750625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanP2_exact : (q11EdgeS005G034082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G034082E2AtanP2 = N3.frac (153145955104839728682770884613686982075750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16b50e1f83744ec8
  have hBridge2 : q11EdgeS005G034082E2AtanP1 = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bd53ec7491816ff6
  have hBridge3 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111243945255 : Int) * (-111243945255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E2AtanDown ^ 2) = (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) := pow_two q11EdgeS005G034082E2AtanDown
  have hBridge10 : (q11EdgeS005G034082E2AtanDown ^ 2) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12375215355897437015025 : Int) * (12375215355897437015025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (153145955104839728682770884613686982075750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082E2AtanP1 * (q11EdgeS005G034082E2AtanDown ^ 2)) = N3.frac (153145955104839728682770884613686982075750625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153145955104839728682770884613686982075750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (153145955104839728682770884613686982075750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082E2AtanP1 * (q11EdgeS005G034082E2AtanDown ^ 2)) = q11EdgeS005G034082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E2AtanDown ^ 2) 1 q11EdgeS005G034082E2AtanP1 q11EdgeS005G034082E2AtanP2 q11EdgeS005G034082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9e25735d2e6eb0a7 : q11EdgeS005G034082E2AtanP3 = N3.frac (1895214175306992094021500202258329161581124853104609194336278140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanP3_exact : (q11EdgeS005G034082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G034082E2AtanP3 = N3.frac (1895214175306992094021500202258329161581124853104609194336278140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e25735d2e6eb0a7
  have hBridge2 : q11EdgeS005G034082E2AtanP2 = N3.frac (153145955104839728682770884613686982075750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16b50e1f83744ec8
  have hBridge3 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111243945255 : Int) * (-111243945255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E2AtanDown ^ 2) = (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) := pow_two q11EdgeS005G034082E2AtanDown
  have hBridge10 : (q11EdgeS005G034082E2AtanDown ^ 2) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153145955104839728682770884613686982075750625 : Int) * (12375215355897437015025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1895214175306992094021500202258329161581124853104609194336278140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082E2AtanP2 * (q11EdgeS005G034082E2AtanDown ^ 2)) = N3.frac (1895214175306992094021500202258329161581124853104609194336278140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1895214175306992094021500202258329161581124853104609194336278140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1895214175306992094021500202258329161581124853104609194336278140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082E2AtanP2 * (q11EdgeS005G034082E2AtanDown ^ 2)) = q11EdgeS005G034082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E2AtanDown ^ 2) 2 q11EdgeS005G034082E2AtanP2 q11EdgeS005G034082E2AtanP3 q11EdgeS005G034082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_634c499fa55b6df6 : q11EdgeS005G034082E2AtanP4 = N3.frac (23453683564973585753119047050992810006730161047025554720576530358847668887465657187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanP4_exact : (q11EdgeS005G034082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G034082E2AtanP4 = N3.frac (23453683564973585753119047050992810006730161047025554720576530358847668887465657187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_634c499fa55b6df6
  have hBridge2 : q11EdgeS005G034082E2AtanP3 = N3.frac (1895214175306992094021500202258329161581124853104609194336278140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e25735d2e6eb0a7
  have hBridge3 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111243945255 : Int) * (-111243945255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E2AtanDown ^ 2) = (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) := pow_two q11EdgeS005G034082E2AtanDown
  have hBridge10 : (q11EdgeS005G034082E2AtanDown ^ 2) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1895214175306992094021500202258329161581124853104609194336278140625 : Int) * (12375215355897437015025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23453683564973585753119047050992810006730161047025554720576530358847668887465657187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082E2AtanP3 * (q11EdgeS005G034082E2AtanDown ^ 2)) = N3.frac (23453683564973585753119047050992810006730161047025554720576530358847668887465657187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23453683564973585753119047050992810006730161047025554720576530358847668887465657187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23453683564973585753119047050992810006730161047025554720576530358847668887465657187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082E2AtanP3 * (q11EdgeS005G034082E2AtanDown ^ 2)) = q11EdgeS005G034082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E2AtanDown ^ 2) 3 q11EdgeS005G034082E2AtanP3 q11EdgeS005G034082E2AtanP4 q11EdgeS005G034082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c0009bef94fc2d6 : q11EdgeS005G034082E2AtanP5 = N3.frac (290244385005620462351298865649663714558800258705950387746151555432764331474436311931796924584447373076181640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanP5_exact : (q11EdgeS005G034082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G034082E2AtanP5 = N3.frac (290244385005620462351298865649663714558800258705950387746151555432764331474436311931796924584447373076181640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c0009bef94fc2d6
  have hBridge2 : q11EdgeS005G034082E2AtanP4 = N3.frac (23453683564973585753119047050992810006730161047025554720576530358847668887465657187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_634c499fa55b6df6
  have hBridge3 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111243945255 : Int) * (-111243945255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E2AtanDown ^ 2) = (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) := pow_two q11EdgeS005G034082E2AtanDown
  have hBridge10 : (q11EdgeS005G034082E2AtanDown ^ 2) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23453683564973585753119047050992810006730161047025554720576530358847668887465657187890625 : Int) * (12375215355897437015025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (290244385005620462351298865649663714558800258705950387746151555432764331474436311931796924584447373076181640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082E2AtanP4 * (q11EdgeS005G034082E2AtanDown ^ 2)) = N3.frac (290244385005620462351298865649663714558800258705950387746151555432764331474436311931796924584447373076181640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290244385005620462351298865649663714558800258705950387746151555432764331474436311931796924584447373076181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (290244385005620462351298865649663714558800258705950387746151555432764331474436311931796924584447373076181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082E2AtanP4 * (q11EdgeS005G034082E2AtanDown ^ 2)) = q11EdgeS005G034082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E2AtanDown ^ 2) 4 q11EdgeS005G034082E2AtanP4 q11EdgeS005G034082E2AtanP5 q11EdgeS005G034082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_579b5bebafcb6542 : q11EdgeS005G034082E2AtanP6 = N3.frac (3591836770284562161499204021962410497914704723304553007322644456133326414297594881110650794733771748865318112864282800362207275390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanP6_exact : (q11EdgeS005G034082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G034082E2AtanP6 = N3.frac (3591836770284562161499204021962410497914704723304553007322644456133326414297594881110650794733771748865318112864282800362207275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_579b5bebafcb6542
  have hBridge2 : q11EdgeS005G034082E2AtanP5 = N3.frac (290244385005620462351298865649663714558800258705950387746151555432764331474436311931796924584447373076181640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c0009bef94fc2d6
  have hBridge3 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111243945255 : Int) * (-111243945255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12375215355897437015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082E2AtanDown ^ 2) = (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanDown) := pow_two q11EdgeS005G034082E2AtanDown
  have hBridge10 : (q11EdgeS005G034082E2AtanDown ^ 2) = N3.frac (12375215355897437015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (290244385005620462351298865649663714558800258705950387746151555432764331474436311931796924584447373076181640625 : Int) * (12375215355897437015025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3591836770284562161499204021962410497914704723304553007322644456133326414297594881110650794733771748865318112864282800362207275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082E2AtanP5 * (q11EdgeS005G034082E2AtanDown ^ 2)) = N3.frac (3591836770284562161499204021962410497914704723304553007322644456133326414297594881110650794733771748865318112864282800362207275390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3591836770284562161499204021962410497914704723304553007322644456133326414297594881110650794733771748865318112864282800362207275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3591836770284562161499204021962410497914704723304553007322644456133326414297594881110650794733771748865318112864282800362207275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082E2AtanP5 * (q11EdgeS005G034082E2AtanDown ^ 2)) = q11EdgeS005G034082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082E2AtanDown ^ 2) 5 q11EdgeS005G034082E2AtanP5 q11EdgeS005G034082E2AtanP6 q11EdgeS005G034082E2AtanP5_exact hBridge19
def q11EdgeS005G034082E2AtanSeries : QI := ⟨((-346443981158527563486382177068543794056483352675373088334098291002429344185056632106534697453956199918881677556226868488023840996303027273511132204570918777755 : Rat) / (1001 * 2 ^ 520)), ((-346443981155341159393187950340975534093634822822809671044890242511333745803875646544033684335703977523241677057299394115267905301973080801887728951958326217829 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G034082E2AtanShifted : QI := ⟨((236159019482512954953854745152908327049004587405032052780881163994993274045989596724236596360226477531094579473475029574269089010544858773889863161402878681402256665803489961 : Rat) / (477313995361328125 * 2 ^ 520)), ((236159019484032350829816949697623731696614971655884586073505996733172980188407906644140228450238682704498644939034793664944542817437644232701891265517558456822629915963424087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G034082E2AtanPositive : QI := ⟨((2337326867011578419167179564509642763517766452114329475914025372897117814721003388090149321294193245238465446838504439047303147789199255256976305620995213114675694498719466153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2337326867013097815051333429050618263195084843581493076085072352355520290499103634658713528209708148485464895710109778291248695523121259793488899909615971086212022389171813719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G034082E2AtanValue : QI := ⟨((-196077326617 : Rat) / 137438953472), ((-784309306467 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2b394fcad10cc4b4 : q11EdgeS005G034082E2AtanSeries.lo = N3.frac (-346443981158527563486382177068543794056483352675373088334098291002429344185056632106534697453956199918881677556226868488023840996303027273511132204570918777755) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a794996ddeb75f1 : q11EdgeS005G034082E2AtanSeries.hi = N3.frac (-346443981155341159393187950340975534093634822822809671044890242511333745803875646544033684335703977523241677057299394115267905301973080801887728951958326217829) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanSeries_exact : atser q11EdgeS005G034082E2AtanRatio = q11EdgeS005G034082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082E2AtanRatio q11EdgeS005G034082E2AtanDown q11EdgeS005G034082E2AtanUp q11EdgeS005G034082E2AtanH0 q11EdgeS005G034082E2AtanP6 q11EdgeS005G034082E2AtanSeries
    q11EdgeS005G034082E2AtanDown_exact q11EdgeS005G034082E2AtanUp_exact q11EdgeS005G034082E2AtanH0_exact q11EdgeS005G034082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082E2AtanDown = N3.frac (-111243945255) (1099511627776) := by simp only [q11EdgeS005G034082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082E2AtanUp = N3.frac (-55621972627) (549755813888) := by simp only [q11EdgeS005G034082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082E2AtanH0 = N3.frac (198158922712324584556130669862184655526534073269902571931088070608833232645343512058206284809866085613529545755542378919977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6df74d2c489c6b6e
  have hBridge7 : q11EdgeS005G034082E2AtanP6 = N3.frac (3591836770284562161499204021962410497914704723304553007322644456133326414297594881110650794733771748865318112864282800362207275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_579b5bebafcb6542
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-111243945255 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G034082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-111243945255 : Int) * (198158922712324584556130669862184655526534073269902571931088070608833232645343512058206284809866085613529545755542378919977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-22043980349999612198152818712775348214094789646729200551085660959392618651823272486072532320885680911872623875354574013406387413859135 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanH0) = N3.frac (-22043980349999612198152818712775348214094789646729200551085660959392618651823272486072532320885680911872623875354574013406387413859135) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G034082E2AtanDown) = N3.frac (111243945255) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-111243945255) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (111243945255 : Int) * (3591836770284562161499204021962410497914704723304553007322644456133326414297594881110650794733771748865318112864282800362207275390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (399570093038431843865461920945262211097860703898781617438845873999925012613167094232441470606785946730439056515634187088331480314517396240234375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G034082E2AtanDown) * q11EdgeS005G034082E2AtanP6) = N3.frac (399570093038431843865461920945262211097860703898781617438845873999925012613167094232441470606785946730439056515634187088331480314517396240234375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (399570093038431843865461920945262211097860703898781617438845873999925012613167094232441470606785946730439056515634187088331480314517396240234375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (399570093038431843865461920945262211097860703898781617438845873999925012613167094232441470606785946730439056515634187088331480314517396240234375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G034082E2AtanDown) * q11EdgeS005G034082E2AtanP6) / (13 : Rat)) = N3.frac (399570093038431843865461920945262211097860703898781617438845873999925012613167094232441470606785946730439056515634187088331480314517396240234375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-22043980349999612198152818712775348214094789646729200551085660959392618651823272486072532320885680911872623875354574013406387413859135 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (399570093038431843865461920945262211097860703898781617438845873999925012613167094232441470606785946730439056515634187088331480314517396240234375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-346443981158527563486382177068543794056483352675373088334098291002429344185056632106534697453956199918881677556226868488023840996303027273511132204570918777755 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanH0) - (((-q11EdgeS005G034082E2AtanDown) * q11EdgeS005G034082E2AtanP6) / (13 : Rat))) = N3.frac (-346443981158527563486382177068543794056483352675373088334098291002429344185056632106534697453956199918881677556226868488023840996303027273511132204570918777755) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-22043980349999612198152818712775348214094789646729200551085660959392618651823272486072532320885680911872623875354574013406387413859135 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (399570093038431843865461920945262211097860703898781617438845873999925012613167094232441470606785946730439056515634187088331480314517396240234375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-346443981158466029692054258564588512920657782294864017785697878633343761920460643654592269721444403932408232520430380873320433331491424225542696525549922684005 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanH0) + (((-q11EdgeS005G034082E2AtanDown) * q11EdgeS005G034082E2AtanP6) / (13 : Rat))) = N3.frac (-346443981158466029692054258564588512920657782294864017785697878633343761920460643654592269721444403932408232520430380873320433331491424225542696525549922684005) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-55621972627 : Int) * 1099511627776 - (-111243945255 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G034082E2AtanUp - q11EdgeS005G034082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-346443981158466029692054258564588512920657782294864017785697878633343761920460643654592269721444403932408232520430380873320433331491424225542696525549922684005 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-346443981155341159393187950340975534093634822822809671044890242511333745803875646544033684335703977523241677057299394115267905301973080801887728951958326217829 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanH0) + (((-q11EdgeS005G034082E2AtanDown) * q11EdgeS005G034082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G034082E2AtanUp - q11EdgeS005G034082E2AtanDown)) = N3.frac (-346443981155341159393187950340975534093634822822809671044890242511333745803875646544033684335703977523241677057299394115267905301973080801887728951958326217829) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G034082E2AtanSeries.lo = N3.frac (-346443981158527563486382177068543794056483352675373088334098291002429344185056632106534697453956199918881677556226868488023840996303027273511132204570918777755) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b394fcad10cc4b4
  have hBridge53 : q11EdgeS005G034082E2AtanSeries.hi = N3.frac (-346443981155341159393187950340975534093634822822809671044890242511333745803875646544033684335703977523241677057299394115267905301973080801887728951958326217829) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a794996ddeb75f1
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-346443981158527563486382177068543794056483352675373088334098291002429344185056632106534697453956199918881677556226868488023840996303027273511132204570918777755 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-346443981158527563486382177068543794056483352675373088334098291002429344185056632106534697453956199918881677556226868488023840996303027273511132204570918777755 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanH0) - (((-q11EdgeS005G034082E2AtanDown) * q11EdgeS005G034082E2AtanP6) / (13 : Rat))) = q11EdgeS005G034082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-346443981155341159393187950340975534093634822822809671044890242511333745803875646544033684335703977523241677057299394115267905301973080801887728951958326217829 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-346443981155341159393187950340975534093634822822809671044890242511333745803875646544033684335703977523241677057299394115267905301973080801887728951958326217829 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G034082E2AtanDown * q11EdgeS005G034082E2AtanH0) + (((-q11EdgeS005G034082E2AtanDown) * q11EdgeS005G034082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G034082E2AtanUp - q11EdgeS005G034082E2AtanDown)) = q11EdgeS005G034082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b3d95574d3af411f : q11EdgeS005G034082E2AtanShifted.lo = N3.frac (236159019482512954953854745152908327049004587405032052780881163994993274045989596724236596360226477531094579473475029574269089010544858773889863161402878681402256665803489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a267c0a25b615497 : q11EdgeS005G034082E2AtanShifted.hi = N3.frac (236159019484032350829816949697623731696614971655884586073505996733172980188407906644140228450238682704498644939034793664944542817437644232701891265517558456822629915963424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanShifted_exact : atanS q11EdgeS005G034082E2AtanReduced = q11EdgeS005G034082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082E2AtanReduced q11EdgeS005G034082E2AtanRatio q11EdgeS005G034082E2AtanIndex q11EdgeS005G034082E2AtanSeries q11EdgeS005G034082E2AtanShifted
    q11EdgeS005G034082E2AtanIndex_exact q11EdgeS005G034082E2AtanRatio_exact q11EdgeS005G034082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082E2AtanSeries.lo = N3.frac (-346443981158527563486382177068543794056483352675373088334098291002429344185056632106534697453956199918881677556226868488023840996303027273511132204570918777755) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b394fcad10cc4b4
  have hBridge9 : q11EdgeS005G034082E2AtanSeries.hi = N3.frac (-346443981155341159393187950340975534093634822822809671044890242511333745803875646544033684335703977523241677057299394115267905301973080801887728951958326217829) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a794996ddeb75f1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-346443981158527563486382177068543794056483352675373088334098291002429344185056632106534697453956199918881677556226868488023840996303027273511132204570918777755 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (236159019482512954953854745152908327049004587405032052780881163994993274045989596724236596360226477531094579473475029574269089010544858773889863161402878681402256665803489961 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G034082E2AtanSeries.lo) = N3.frac (236159019482512954953854745152908327049004587405032052780881163994993274045989596724236596360226477531094579473475029574269089010544858773889863161402878681402256665803489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-346443981155341159393187950340975534093634822822809671044890242511333745803875646544033684335703977523241677057299394115267905301973080801887728951958326217829 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (236159019484032350829816949697623731696614971655884586073505996733172980188407906644140228450238682704498644939034793664944542817437644232701891265517558456822629915963424087 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G034082E2AtanSeries.hi) = N3.frac (236159019484032350829816949697623731696614971655884586073505996733172980188407906644140228450238682704498644939034793664944542817437644232701891265517558456822629915963424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082E2AtanShifted.lo = N3.frac (236159019482512954953854745152908327049004587405032052780881163994993274045989596724236596360226477531094579473475029574269089010544858773889863161402878681402256665803489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3d95574d3af411f
  have hBridge21 : q11EdgeS005G034082E2AtanShifted.hi = N3.frac (236159019484032350829816949697623731696614971655884586073505996733172980188407906644140228450238682704498644939034793664944542817437644232701891265517558456822629915963424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a267c0a25b615497
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (236159019482512954953854745152908327049004587405032052780881163994993274045989596724236596360226477531094579473475029574269089010544858773889863161402878681402256665803489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (236159019482512954953854745152908327049004587405032052780881163994993274045989596724236596360226477531094579473475029574269089010544858773889863161402878681402256665803489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G034082E2AtanSeries.lo) = q11EdgeS005G034082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (236159019484032350829816949697623731696614971655884586073505996733172980188407906644140228450238682704498644939034793664944542817437644232701891265517558456822629915963424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (236159019484032350829816949697623731696614971655884586073505996733172980188407906644140228450238682704498644939034793664944542817437644232701891265517558456822629915963424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G034082E2AtanSeries.hi) = q11EdgeS005G034082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_51b2b64586dba143 : q11EdgeS005G034082E2AtanPositive.lo = N3.frac (2337326867011578419167179564509642763517766452114329475914025372897117814721003388090149321294193245238465446838504439047303147789199255256976305620995213114675694498719466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d77e12d95c07e9bf : q11EdgeS005G034082E2AtanPositive.hi = N3.frac (2337326867013097815051333429050618263195084843581493076085072352355520290499103634658713528209708148485464895710109778291248695523121259793488899909615971086212022389171813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082E2AtanPositive_exact : atanP q11EdgeS005G034082E2AtanMagnitude = q11EdgeS005G034082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082E2AtanMagnitude q11EdgeS005G034082E2AtanReduced q11EdgeS005G034082E2AtanShifted q11EdgeS005G034082E2AtanPositive
    q11EdgeS005G034082E2AtanReduced_exact q11EdgeS005G034082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082E2AtanMagnitude = N3.frac (580802442064812348015631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 84305063489450000000000 < (580802442064812348015631 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082E2AtanShifted.lo = N3.frac (236159019482512954953854745152908327049004587405032052780881163994993274045989596724236596360226477531094579473475029574269089010544858773889863161402878681402256665803489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3d95574d3af411f
  have hBridge24 : q11EdgeS005G034082E2AtanShifted.hi = N3.frac (236159019484032350829816949697623731696614971655884586073505996733172980188407906644140228450238682704498644939034793664944542817437644232701891265517558456822629915963424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a267c0a25b615497
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (236159019484032350829816949697623731696614971655884586073505996733172980188407906644140228450238682704498644939034793664944542817437644232701891265517558456822629915963424087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2337326867011578419167179564509642763517766452114329475914025372897117814721003388090149321294193245238465446838504439047303147789199255256976305620995213114675694498719466153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082E2AtanShifted.hi) = N3.frac (2337326867011578419167179564509642763517766452114329475914025372897117814721003388090149321294193245238465446838504439047303147789199255256976305620995213114675694498719466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (236159019482512954953854745152908327049004587405032052780881163994993274045989596724236596360226477531094579473475029574269089010544858773889863161402878681402256665803489961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2337326867013097815051333429050618263195084843581493076085072352355520290499103634658713528209708148485464895710109778291248695523121259793488899909615971086212022389171813719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082E2AtanShifted.lo) = N3.frac (2337326867013097815051333429050618263195084843581493076085072352355520290499103634658713528209708148485464895710109778291248695523121259793488899909615971086212022389171813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082E2AtanPositive.lo = N3.frac (2337326867011578419167179564509642763517766452114329475914025372897117814721003388090149321294193245238465446838504439047303147789199255256976305620995213114675694498719466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51b2b64586dba143
  have hBridge46 : q11EdgeS005G034082E2AtanPositive.hi = N3.frac (2337326867013097815051333429050618263195084843581493076085072352355520290499103634658713528209708148485464895710109778291248695523121259793488899909615971086212022389171813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d77e12d95c07e9bf
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2337326867011578419167179564509642763517766452114329475914025372897117814721003388090149321294193245238465446838504439047303147789199255256976305620995213114675694498719466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2337326867011578419167179564509642763517766452114329475914025372897117814721003388090149321294193245238465446838504439047303147789199255256976305620995213114675694498719466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082E2AtanShifted.hi) = q11EdgeS005G034082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2337326867013097815051333429050618263195084843581493076085072352355520290499103634658713528209708148485464895710109778291248695523121259793488899909615971086212022389171813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2337326867013097815051333429050618263195084843581493076085072352355520290499103634658713528209708148485464895710109778291248695523121259793488899909615971086212022389171813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082E2AtanShifted.lo) = q11EdgeS005G034082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082E2AtanValue_exact : atanI q11EdgeS005G034082E2AtanArgument = q11EdgeS005G034082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082E2AtanArgument q11EdgeS005G034082E2AtanMagnitude q11EdgeS005G034082E2AtanPositive q11EdgeS005G034082E2AtanValue
    q11EdgeS005G034082E2AtanMagnitude_exact q11EdgeS005G034082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082E2AtanArgument = N3.frac (-580802442064812348015631) (84305063489450000000000) := by simp only [q11EdgeS005G034082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-580802442064812348015631 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G034082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082E2AtanPositive.lo = N3.frac (2337326867011578419167179564509642763517766452114329475914025372897117814721003388090149321294193245238465446838504439047303147789199255256976305620995213114675694498719466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51b2b64586dba143
  have hBridge10 : q11EdgeS005G034082E2AtanPositive.hi = N3.frac (2337326867013097815051333429050618263195084843581493076085072352355520290499103634658713528209708148485464895710109778291248695523121259793488899909615971086212022389171813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d77e12d95c07e9bf
  have hBridge11 : (-q11EdgeS005G034082E2AtanPositive.hi) = N3.frac (-2337326867013097815051333429050618263195084843581493076085072352355520290499103634658713528209708148485464895710109778291248695523121259793488899909615971086212022389171813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2337326867013097815051333429050618263195084843581493076085072352355520290499103634658713528209708148485464895710109778291248695523121259793488899909615971086212022389171813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1568618612936 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-2337326867013097815051333429050618263195084843581493076085072352355520290499103634658713528209708148485464895710109778291248695523121259793488899909615971086212022389171813719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1216384858223786973739755442554100299150715574760184065283506543630673413237791352935973317431451519073284012520946306094386650741588149186281895280920401020742541284061741056 rfl
  have hInt14 : (-2337326867013097815051333429050618263195084843581493076085072352355520290499103634658713528209708148485464895710109778291248695523121259793488899909615971086212022389171813719 : Int) * 1099511627776 < ((-1568618612936 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 421947141028232032201846000708113076533713769284369861852880786101441551862748261783103363777663511580734772884897509445726586159627490036909032777562286979257458715938258943 rfl
  have hBridge15 : (rdn (-q11EdgeS005G034082E2AtanPositive.hi)) = N3.frac (-1568618612936) 1099511627776 := root129_rdn_cert (-1568618612936 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G034082E2AtanPositive.lo) = N3.frac (-2337326867011578419167179564509642763517766452114329475914025372897117814721003388090149321294193245238465446838504439047303147789199255256976305620995213114675694498719466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2337326867011578419167179564509642763517766452114329475914025372897117814721003388090149321294193245238465446838504439047303147789199255256976305620995213114675694498719466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1568618612934 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-2337326867011578419167179564509642763517766452114329475914025372897117814721003388090149321294193245238465446838504439047303147789199255256976305620995213114675694498719466153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1248646300793938293687132700435194272149325108479926548623260237225972725646241275065164014517848305012938205478364832186764754406191482569181318449273467369671422537233334271 rfl
  have hInt19 : (-2337326867011578419167179564509642763517766452114329475914025372897117814721003388090149321294193245238465446838504439047303147789199255256976305620995213114675694498719466153 : Int) * 1099511627776 ≤ (-1568618612934 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 389685698458080712254468742827019103535104235564627378513127092506142239454298339653912666691266725641080579927478983353348482495024156654009609609209220630328577462766665728 rfl
  have hBridge20 : (rup (-q11EdgeS005G034082E2AtanPositive.lo)) = N3.frac (-1568618612934) 1099511627776 := root129_rup_cert (-1568618612934 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082E2AtanValue.lo = N3.frac (-196077326617) (137438953472) := by simp only [q11EdgeS005G034082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G034082E2AtanValue.hi = N3.frac (-784309306467) (549755813888) := by simp only [q11EdgeS005G034082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1568618612936 : Int) * 137438953472 = (-196077326617 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G034082E2AtanPositive.hi)) = q11EdgeS005G034082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1568618612934 : Int) * 549755813888 = (-784309306467 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G034082E2AtanPositive.lo)) = q11EdgeS005G034082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G034082E2 : EV := ⟨⟨((89528195255 : Rat) / 1099511627776), ((44764097629 : Rat) / 549755813888)⟩, ⟨((1658537592319 : Rat) / 2199023255552), ((1658537592321 : Rat) / 2199023255552)⟩, ⟨((-196077326617 : Rat) / 137438953472), ((-784309306467 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G034082E2AtU_exact : edge q11EdgeS005G034082E2U q11EdgeS005G034082Y = q11EdgeS005G034082E2 := by
  refine q11Edge082_exact q11EdgeS005G034082E2U q11EdgeS005G034082Y q11EdgeS005G034082E2LogArgument q11EdgeS005G034082E2AtanArgument q11EdgeS005G034082E2LogValue q11EdgeS005G034082E2AtanValue q11EdgeS005G034082E2
    q11EdgeS005G034082E2LogArgument_exact q11EdgeS005G034082E2AtanArgument_exact q11EdgeS005G034082E2LogValue_exact q11EdgeS005G034082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082E2U = N3.frac (-580802442064812348015631) (276060572069952724405000) := by simp only [q11EdgeS005G034082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-580802442064812348015631 : Int) * 1 < (0 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G034082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082E2LogValue.lo = N3.frac (1658537592319) (1099511627776) := by simp only [q11EdgeS005G034082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082E2LogValue.hi = N3.frac (1658537592321) (1099511627776) := by simp only [q11EdgeS005G034082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1658537592319 : Int) * (2199023255552 : Int) = (1658537592319 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.lo) = N3.frac (1658537592319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1658537592321 : Int) * (2199023255552 : Int) = (1658537592321 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.hi) = N3.frac (1658537592321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082E2AtanValue.lo = N3.frac (-196077326617) (137438953472) := by simp only [q11EdgeS005G034082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082E2AtanValue.hi = N3.frac (-784309306467) (549755813888) := by simp only [q11EdgeS005G034082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1658537592321 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-540485663231 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.hi) - (1 : Rat)) = N3.frac (-540485663231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-580802442064812348015631 : Int) * (-540485663231 : Int) * (607063617922814963499814942146560000 : Int) = (313915393105584555004786707789963761 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.hi) - (1 : Rat))) = N3.frac (313915393105584555004786707789963761) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (59283556437774898779278802944 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (-196077326617 : Int) * (59283556437774898779278802944 : Int) = (-25828611670762202162016640625 : Int) * 55212114413990544881 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082E2AtanValue.lo) = N3.frac (-25828611670762202162016640625) (59283556437774898779278802944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (59283556437774898779278802944 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((313915393105584555004786707789963761 : Int) * 59283556437774898779278802944 + (-25828611670762202162016640625 : Int) * 607063617922814963499814942146560000) * (607063617922814963499814942146560000 : Int) = (49430409596979604865736307789963761 : Int) * 607063617922814963499814942146560000 * 59283556437774898779278802944 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082E2AtanValue.lo)) = N3.frac (49430409596979604865736307789963761) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1658537592319 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-540485663233 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.lo) - (1 : Rat)) = N3.frac (-540485663233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-580802442064812348015631 : Int) * (-540485663233 : Int) * (607063617922814963499814942146560000 : Int) = (313915393106746159888916332485995023 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.lo) - (1 : Rat))) = N3.frac (313915393106746159888916332485995023) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (-784309306467 : Int) * (237134225751099595117115211776 : Int) = (-103314446682917081986364296875 : Int) * 55212114413990544881 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082E2AtanValue.hi) = N3.frac (-103314446682917081986364296875) (237134225751099595117115211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((313915393106746159888916332485995023 : Int) * 237134225751099595117115211776 + (-103314446682917081986364296875 : Int) * 607063617922814963499814942146560000) * (607063617922814963499814942146560000 : Int) = (49430409598478430003823732485995023 : Int) * 607063617922814963499814942146560000 * 237134225751099595117115211776 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082E2AtanValue.hi)) = N3.frac (49430409598478430003823732485995023) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt79 : (89528195255 : Int) * 607063617922814963499814942146560000 ≤ (49430409596979604865736307789963761 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (49430409596979604865736307789963761 : Int) * 1099511627776 < ((89528195255 : Int)+1) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082E2AtanValue.lo))) = N3.frac (89528195255) 1099511627776 := root129_rdn_cert (89528195255 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt83 : ((89528195258 : Int)-1) * 607063617922814963499814942146560000 < (49430409598478430003823732485995023 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (49430409598478430003823732485995023 : Int) * 1099511627776 ≤ (89528195258 : Int) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082E2AtanValue.hi))) = N3.frac (89528195258) 1099511627776 := root129_rup_cert (89528195258 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082E2.g.lo = N3.frac (89528195255) (1099511627776) := by simp only [q11EdgeS005G034082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (89528195255 : Int) * 1099511627776 = (89528195255 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082E2AtanValue.lo))) = q11EdgeS005G034082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082E2.g.hi = N3.frac (44764097629) (549755813888) := by simp only [q11EdgeS005G034082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (89528195258 : Int) * 549755813888 = (44764097629 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082E2AtanValue.hi))) = q11EdgeS005G034082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082E2.l.lo = N3.frac (1658537592319) (2199023255552) := by simp only [q11EdgeS005G034082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1658537592319 : Int) * 2199023255552 = (1658537592319 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.lo) = q11EdgeS005G034082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082E2.l.hi = N3.frac (1658537592321) (2199023255552) := by simp only [q11EdgeS005G034082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1658537592321 : Int) * 2199023255552 = (1658537592321 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082E2LogValue.hi) = q11EdgeS005G034082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082E2.a.lo = N3.frac (-196077326617) (137438953472) := by simp only [q11EdgeS005G034082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-196077326617 : Int) * 137438953472 = (-196077326617 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082E2AtanValue.lo = q11EdgeS005G034082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082E2.a.hi = N3.frac (-784309306467) (549755813888) := by simp only [q11EdgeS005G034082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-784309306467 : Int) * 549755813888 = (-784309306467 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082E2AtanValue.hi = q11EdgeS005G034082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082E2_exact : edge (q11EdgeS005G034082X - 2) q11EdgeS005G034082Y = q11EdgeS005G034082E2 := by
  rw [q11EdgeS005G034082E2U_exact]
  exact q11EdgeS005G034082E2AtU_exact

end Li2Lean.P0.Q11Data
end
