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

def q11EdgeS005G034082P04U : Rat := ((-235726726977371442509381 : Rat) / 276060572069952724405000)
def q11EdgeS005G034082P04LogArgument : Rat := ((62674433541424412822783453966080249254273003161 : Rat) / 76209439451589562229298702971681882604025000000)
def q11EdgeS005G034082P04AtanArgument : Rat := ((-235726726977371442509381 : Rat) / 84305063489450000000000)
theorem q11EdgeS005G034082P04U_exact : q11EdgeS005G034082X - pinnedEdge 4 = q11EdgeS005G034082P04U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 32 - (24 : Int) * 276060572069952724405000) * (276060572069952724405000 : Int) = (-235726726977371442509381 : Int) * 276060572069952724405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X - pinnedEdge 4) = N3.frac (-235726726977371442509381) (276060572069952724405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082P04U = N3.frac (-235726726977371442509381) (276060572069952724405000) := by simp only [q11EdgeS005G034082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-235726726977371442509381 : Int) * 276060572069952724405000 = (-235726726977371442509381 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X - pinnedEdge 4) = q11EdgeS005G034082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082P04LogArgument_exact : q11EdgeS005G034082P04U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082P04LogArgument := by
  have hBridge1 : q11EdgeS005G034082P04U = N3.frac (-235726726977371442509381) (276060572069952724405000) := by simp only [q11EdgeS005G034082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-235726726977371442509381 : Int) * (-235726726977371442509381 : Int) * (76209439451589562229298702971681882604025000000 : Int) = (55567089811464217412522151466080249254273003161 : Int) * 276060572069952724405000 * 276060572069952724405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P04U * q11EdgeS005G034082P04U) = N3.frac (55567089811464217412522151466080249254273003161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04U ^ 2) = (q11EdgeS005G034082P04U * q11EdgeS005G034082P04U) := pow_two q11EdgeS005G034082P04U
  have hBridge8 : (q11EdgeS005G034082P04U ^ 2) = N3.frac (55567089811464217412522151466080249254273003161) (76209439451589562229298702971681882604025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((55567089811464217412522151466080249254273003161 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 76209439451589562229298702971681882604025000000) * (76209439451589562229298702971681882604025000000 : Int) = (62674433541424412822783453966080249254273003161 : Int) * 76209439451589562229298702971681882604025000000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082P04U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (62674433541424412822783453966080249254273003161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082P04LogArgument = N3.frac (62674433541424412822783453966080249254273003161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62674433541424412822783453966080249254273003161 : Int) * 76209439451589562229298702971681882604025000000 = (62674433541424412822783453966080249254273003161 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082P04U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082P04AtanArgument_exact : q11EdgeS005G034082P04U / q11EdgeS005G034082Y = q11EdgeS005G034082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G034082P04U = N3.frac (-235726726977371442509381) (276060572069952724405000) := by simp only [q11EdgeS005G034082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-235726726977371442509381 : Int) * 55212114413990544881 * (84305063489450000000000 : Int) = (-235726726977371442509381 : Int) * 276060572069952724405000 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P04U / q11EdgeS005G034082Y) = N3.frac (-235726726977371442509381) (84305063489450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082P04AtanArgument = N3.frac (-235726726977371442509381) (84305063489450000000000) := by simp only [q11EdgeS005G034082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-235726726977371442509381 : Int) * 84305063489450000000000 = (-235726726977371442509381 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P04U / q11EdgeS005G034082Y) = q11EdgeS005G034082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082P04LogK : Int := 0
def q11EdgeS005G034082P04LogDown : Rat := ((904235340647 : Rat) / 1099511627776)
def q11EdgeS005G034082P04LogUp : Rat := ((113029417581 : Rat) / 137438953472)
def q11EdgeS005G034082P04LogY : Rat := ((-195276287129 : Rat) / 2003746968423)
theorem q11EdgeS005G034082P04LogK_exact : logRed q11EdgeS005G034082P04LogArgument = q11EdgeS005G034082P04LogK := by
  have hBridge1 : q11EdgeS005G034082P04LogArgument = N3.frac (62674433541424412822783453966080249254273003161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (76209439451589562229298702971681882604025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3262350852720454843641919301906902921051753559 : Int) * 62674433541424412822783453966080249254273003161 + (2682948374623856340200120514698242571719084808 : Int) * 76209439451589562229298702971681882604025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082P04LogArgument.num = (62674433541424412822783453966080249254273003161 : Int) ∧ q11EdgeS005G034082P04LogArgument.den = (76209439451589562229298702971681882604025000000 : Nat) := N3.canonical hInt2 (-3262350852720454843641919301906902921051753559) (2682948374623856340200120514698242571719084808) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 155 ≤ 62674433541424412822783453966080249254273003161 := by decide +kernel
  have hInt6 : (62674433541424412822783453966080249254273003161 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 62674433541424412822783453966080249254273003161 = 155 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 155 ≤ 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hInt9 : (76209439451589562229298702971681882604025000000 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 76209439451589562229298702971681882604025000000 = 155 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62674433541424412822783453966080249254273003161 : Int) * 1 * (76209439451589562229298702971681882604025000000 : Int) = (62674433541424412822783453966080249254273003161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P04LogArgument / pow2z (0 : Int)) = N3.frac (62674433541424412822783453966080249254273003161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (62674433541424412822783453966080249254273003161 : Int) * 3 ≤ (4 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G034082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 76209439451589562229298702971681882604025000000 ≤ (62674433541424412822783453966080249254273003161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G034082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (155 : Int) - 155 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 62674433541424412822783453966080249254273003161 : Int) - (Nat.log2 76209439451589562229298702971681882604025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G034082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G034082P04LogDown_exact : rdn (q11EdgeS005G034082P04LogArgument / pow2z q11EdgeS005G034082P04LogK) = q11EdgeS005G034082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G034082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G034082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P04LogArgument = N3.frac (62674433541424412822783453966080249254273003161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (62674433541424412822783453966080249254273003161 : Int) * 1 * (76209439451589562229298702971681882604025000000 : Int) = (62674433541424412822783453966080249254273003161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P04LogArgument / pow2z q11EdgeS005G034082P04LogK) = N3.frac (62674433541424412822783453966080249254273003161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (76209439451589562229298702971681882604025000000 : Nat) := by decide +kernel
  have hInt17 : (904235340647 : Int) * 76209439451589562229298702971681882604025000000 ≤ (62674433541424412822783453966080249254273003161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (62674433541424412822783453966080249254273003161 : Int) * 1099511627776 < ((904235340647 : Int)+1) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G034082P04LogArgument / pow2z q11EdgeS005G034082P04LogK)) = N3.frac (904235340647) 1099511627776 := root129_rdn_cert (904235340647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082P04LogDown = N3.frac (904235340647) (1099511627776) := by simp only [q11EdgeS005G034082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (904235340647 : Int) * 1099511627776 = (904235340647 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G034082P04LogArgument / pow2z q11EdgeS005G034082P04LogK)) = q11EdgeS005G034082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082P04LogUp_exact : rup (q11EdgeS005G034082P04LogArgument / pow2z q11EdgeS005G034082P04LogK) = q11EdgeS005G034082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G034082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G034082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P04LogArgument = N3.frac (62674433541424412822783453966080249254273003161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (62674433541424412822783453966080249254273003161 : Int) * 1 * (76209439451589562229298702971681882604025000000 : Int) = (62674433541424412822783453966080249254273003161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P04LogArgument / pow2z q11EdgeS005G034082P04LogK) = N3.frac (62674433541424412822783453966080249254273003161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (76209439451589562229298702971681882604025000000 : Nat) := by decide +kernel
  have hInt17 : ((904235340648 : Int)-1) * 76209439451589562229298702971681882604025000000 < (62674433541424412822783453966080249254273003161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (62674433541424412822783453966080249254273003161 : Int) * 1099511627776 ≤ (904235340648 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G034082P04LogArgument / pow2z q11EdgeS005G034082P04LogK)) = N3.frac (904235340648) 1099511627776 := root129_rup_cert (904235340648 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082P04LogUp = N3.frac (113029417581) (137438953472) := by simp only [q11EdgeS005G034082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (904235340648 : Int) * 137438953472 = (113029417581 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G034082P04LogArgument / pow2z q11EdgeS005G034082P04LogK)) = q11EdgeS005G034082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082P04LogY_exact : logCoordinate q11EdgeS005G034082P04LogDown = q11EdgeS005G034082P04LogY := by
  have hBridge1 : q11EdgeS005G034082P04LogDown = N3.frac (904235340647) (1099511627776) := by simp only [q11EdgeS005G034082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((904235340647 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-195276287129 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082P04LogDown - (1 : Rat)) = N3.frac (-195276287129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((904235340647 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2003746968423 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P04LogDown + (1 : Rat)) = N3.frac (2003746968423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-195276287129 : Int) * 1099511627776 * (2003746968423 : Int) = (-195276287129 : Int) * 1099511627776 * (2003746968423 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082P04LogDown - (1 : Rat)) / (q11EdgeS005G034082P04LogDown + (1 : Rat))) = N3.frac (-195276287129) (2003746968423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082P04LogDown = ((q11EdgeS005G034082P04LogDown - (1 : Rat)) / (q11EdgeS005G034082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082P04LogDown = N3.frac (-195276287129) (2003746968423) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-195276287129 : Int) * 2003746968423 = (-195276287129 : Int) * 2003746968423 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082P04LogDown = q11EdgeS005G034082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082P04LogH0 : Rat := ((5233345357983873385798445033778987122590151097388177199936144252213672902168327850238161357982923580396688352306391342819964 : Rat) / 5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245)
def q11EdgeS005G034082P04LogH1 : Rat := ((435588513608492770778306728418624960405300530242426495021348703047779742960585892433555403131459959 : Rat) / 1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405)
def q11EdgeS005G034082P04LogH2 : Rat := ((65165143423543223288248811875086421947068043093616651656258703598953552864 : Rat) / 323613979557361410326990933099568370167392512251751556893420532484689015445)
def q11EdgeS005G034082P04LogH3 : Rat := ((16240246115118048945181093841076643091434932317285 : Rat) / 112841682555857471352478680596306281902880790677287)
def q11EdgeS005G034082P04LogH4 : Rat := ((449577944474161428381212 : Rat) / 4015001913464362959106929)
def q11EdgeS005G034082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P04LogP1 : Rat := ((38132828314887651062641 : Rat) / 4015001913464362959106929)
def q11EdgeS005G034082P04LogP2 : Rat := ((1454112595292697373745645749243555696505894881 : Rat) / 16120240365122495907496954370900897414697255811041)
def q11EdgeS005G034082P04LogP3 : Rat := ((55449425946812138121412625659200957129518766022029187115840292240721 : Rat) / 64722795911472282065398186619913674033478502450350311378684106496937803089)
def q11EdgeS005G034082P04LogP4 : Rat := ((2114443439788863900459603373364130355286837038874157351913723946217493313945513982622004161 : Rat) / 259862149429324660170174425176073158240302898078359979417021598974791637708952784761978442697503681)
def q11EdgeS005G034082P04LogP5 : Rat := ((80629708671009231491561317470950714426728837612387591921863358181201901899938672522438312341055960554940773649201 : Rat) / 1043347027195700725550213382970228988370989858354653954807402347143995463083776681897781488047181192206580097121753450105649)
def q11EdgeS005G034082P04LogP6 : Rat := ((3074638837831003180159045455126817440467393057615385704220503315725864504650976475679260276674667633173821673801957154069645919010599841 : Rat) / 4189040310598093151383607825449624082837393543772687716886815526783254292501615914982303240738759825110699847889158206959953005671187006921737941921)
theorem q11EdgeS005G034082P04LogH6_exact : hsum (q11EdgeS005G034082P04LogY ^ 2) 6 0 = q11EdgeS005G034082P04LogH6 := by
  have hBridge1 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge8 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082P04LogH5_exact : hsum (q11EdgeS005G034082P04LogY ^ 2) 5 1 = q11EdgeS005G034082P04LogH5 := by
  have hBridge1 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge8 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (38132828314887651062641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4015001913464362959106929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH6)) = q11EdgeS005G034082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P04LogY ^ 2) 5 0 q11EdgeS005G034082P04LogH6 q11EdgeS005G034082P04LogH5 q11EdgeS005G034082P04LogH6_exact hBridge32
theorem q11EdgeS005G034082P04LogH4_exact : hsum (q11EdgeS005G034082P04LogY ^ 2) 4 2 = q11EdgeS005G034082P04LogH4 := by
  have hBridge1 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge8 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P04LogH4 = N3.frac (449577944474161428381212) (4015001913464362959106929) := by simp only [q11EdgeS005G034082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (38132828314887651062641 : Int) * (1 : Int) * (4015001913464362959106929 : Int) = (3466620755898877369331 : Int) * 4015001913464362959106929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH5) = N3.frac (3466620755898877369331) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4015001913464362959106929 + (3466620755898877369331 : Int) * 9) * (4015001913464362959106929 : Int) = (449577944474161428381212 : Int) * 9 * 4015001913464362959106929 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH5)) = N3.frac (449577944474161428381212) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (449577944474161428381212 : Int) * 4015001913464362959106929 = (449577944474161428381212 : Int) * 4015001913464362959106929 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH5)) = q11EdgeS005G034082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P04LogY ^ 2) 4 1 q11EdgeS005G034082P04LogH5 q11EdgeS005G034082P04LogH4 q11EdgeS005G034082P04LogH5_exact hBridge32
theorem q11EdgeS005G034082P04LogH3_exact : hsum (q11EdgeS005G034082P04LogY ^ 2) 3 3 = q11EdgeS005G034082P04LogH3 := by
  have hBridge1 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge8 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P04LogH3 = N3.frac (16240246115118048945181093841076643091434932317285) (112841682555857471352478680596306281902880790677287) := by simp only [q11EdgeS005G034082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P04LogH4 = N3.frac (449577944474161428381212) (4015001913464362959106929) := by simp only [q11EdgeS005G034082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16120240365122495907496954370900897414697255811041 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (38132828314887651062641 : Int) * (449577944474161428381212 : Int) * (16120240365122495907496954370900897414697255811041 : Int) = (17143678570793291097734210025106525248239500892 : Int) * 4015001913464362959106929 * 4015001913464362959106929 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH4) = N3.frac (17143678570793291097734210025106525248239500892) (16120240365122495907496954370900897414697255811041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16120240365122495907496954370900897414697255811041 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (112841682555857471352478680596306281902880790677287 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16120240365122495907496954370900897414697255811041 + (17143678570793291097734210025106525248239500892 : Int) * 7) * (112841682555857471352478680596306281902880790677287 : Int) = (16240246115118048945181093841076643091434932317285 : Int) * 7 * 16120240365122495907496954370900897414697255811041 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH4)) = N3.frac (16240246115118048945181093841076643091434932317285) (112841682555857471352478680596306281902880790677287) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112841682555857471352478680596306281902880790677287 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (112841682555857471352478680596306281902880790677287 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16240246115118048945181093841076643091434932317285 : Int) * 112841682555857471352478680596306281902880790677287 = (16240246115118048945181093841076643091434932317285 : Int) * 112841682555857471352478680596306281902880790677287 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH4)) = q11EdgeS005G034082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P04LogY ^ 2) 3 2 q11EdgeS005G034082P04LogH4 q11EdgeS005G034082P04LogH3 q11EdgeS005G034082P04LogH4_exact hBridge32
theorem q11EdgeS005G034082P04LogH2_exact : hsum (q11EdgeS005G034082P04LogY ^ 2) 2 4 = q11EdgeS005G034082P04LogH2 := by
  have hBridge1 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge8 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P04LogH2 = N3.frac (65165143423543223288248811875086421947068043093616651656258703598953552864) (323613979557361410326990933099568370167392512251751556893420532484689015445) := by simp only [q11EdgeS005G034082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P04LogH3 = N3.frac (16240246115118048945181093841076643091434932317285) (112841682555857471352478680596306281902880790677287) := by simp only [q11EdgeS005G034082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (112841682555857471352478680596306281902880790677287 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64722795911472282065398186619913674033478502450350311378684106496937803089 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (38132828314887651062641 : Int) * (16240246115118048945181093841076643091434932317285 : Int) * (64722795911472282065398186619913674033478502450350311378684106496937803089 : Int) = (88469502414188244570125051034549582717908128653268055514919420403149955 : Int) * 4015001913464362959106929 * 112841682555857471352478680596306281902880790677287 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH3) = N3.frac (88469502414188244570125051034549582717908128653268055514919420403149955) (64722795911472282065398186619913674033478502450350311378684106496937803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (64722795911472282065398186619913674033478502450350311378684106496937803089 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (323613979557361410326990933099568370167392512251751556893420532484689015445 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 64722795911472282065398186619913674033478502450350311378684106496937803089 + (88469502414188244570125051034549582717908128653268055514919420403149955 : Int) * 5) * (323613979557361410326990933099568370167392512251751556893420532484689015445 : Int) = (65165143423543223288248811875086421947068043093616651656258703598953552864 : Int) * 5 * 64722795911472282065398186619913674033478502450350311378684106496937803089 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH3)) = N3.frac (65165143423543223288248811875086421947068043093616651656258703598953552864) (323613979557361410326990933099568370167392512251751556893420532484689015445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (323613979557361410326990933099568370167392512251751556893420532484689015445 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (323613979557361410326990933099568370167392512251751556893420532484689015445 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65165143423543223288248811875086421947068043093616651656258703598953552864 : Int) * 323613979557361410326990933099568370167392512251751556893420532484689015445 = (65165143423543223288248811875086421947068043093616651656258703598953552864 : Int) * 323613979557361410326990933099568370167392512251751556893420532484689015445 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH3)) = q11EdgeS005G034082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P04LogY ^ 2) 2 3 q11EdgeS005G034082P04LogH3 q11EdgeS005G034082P04LogH2 q11EdgeS005G034082P04LogH3_exact hBridge32
theorem q11EdgeS005G034082P04LogH1_exact : hsum (q11EdgeS005G034082P04LogY ^ 2) 1 5 = q11EdgeS005G034082P04LogH1 := by
  have hBridge1 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge8 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P04LogH1 = N3.frac (435588513608492770778306728418624960405300530242426495021348703047779742960585892433555403131459959) (1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405) := by simp only [q11EdgeS005G034082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P04LogH2 = N3.frac (65165143423543223288248811875086421947068043093616651656258703598953552864) (323613979557361410326990933099568370167392512251751556893420532484689015445) := by simp only [q11EdgeS005G034082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (323613979557361410326990933099568370167392512251751556893420532484689015445 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (38132828314887651062641 : Int) * (65165143423543223288248811875086421947068043093616651656258703598953552864 : Int) * (1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405 : Int) = (2484931226285003828016019791836363338129033445159862659646038089793680112331251163591331968953824 : Int) * 4015001913464362959106929 * 323613979557361410326990933099568370167392512251751556893420532484689015445 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH2) = N3.frac (2484931226285003828016019791836363338129033445159862659646038089793680112331251163591331968953824) (1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405 + (2484931226285003828016019791836363338129033445159862659646038089793680112331251163591331968953824 : Int) * 3) * (1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405 : Int) = (435588513608492770778306728418624960405300530242426495021348703047779742960585892433555403131459959 : Int) * 3 * 1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH2)) = N3.frac (435588513608492770778306728418624960405300530242426495021348703047779742960585892433555403131459959) (1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (435588513608492770778306728418624960405300530242426495021348703047779742960585892433555403131459959 : Int) * 1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405 = (435588513608492770778306728418624960405300530242426495021348703047779742960585892433555403131459959 : Int) * 1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH2)) = q11EdgeS005G034082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P04LogY ^ 2) 1 4 q11EdgeS005G034082P04LogH2 q11EdgeS005G034082P04LogH1 q11EdgeS005G034082P04LogH2_exact hBridge32
theorem q11EdgeS005G034082P04LogH0_exact : hsum (q11EdgeS005G034082P04LogY ^ 2) 0 6 = q11EdgeS005G034082P04LogH0 := by
  have hBridge1 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge8 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P04LogH0 = N3.frac (5233345357983873385798445033778987122590151097388177199936144252213672902168327850238161357982923580396688352306391342819964) (5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245) := by simp only [q11EdgeS005G034082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P04LogH1 = N3.frac (435588513608492770778306728418624960405300530242426495021348703047779742960585892433555403131459959) (1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405) := by simp only [q11EdgeS005G034082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (38132828314887651062641 : Int) * (435588513608492770778306728418624960405300530242426495021348703047779742960585892433555403131459959 : Int) * (5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245 : Int) = (16610222005369758047378118927842180735201805614907425899132516493695586749444440749253917747017619363787866697624092291719 : Int) * 4015001913464362959106929 * 1299310747146623300850872125880365791201514490391799897085107994873958188544763923809892213487518405 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH1) = N3.frac (16610222005369758047378118927842180735201805614907425899132516493695586749444440749253917747017619363787866697624092291719) (5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245 + (16610222005369758047378118927842180735201805614907425899132516493695586749444440749253917747017619363787866697624092291719 : Int) * 1) * (5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245 : Int) = (5233345357983873385798445033778987122590151097388177199936144252213672902168327850238161357982923580396688352306391342819964 : Int) * 1 * 5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH1)) = N3.frac (5233345357983873385798445033778987122590151097388177199936144252213672902168327850238161357982923580396688352306391342819964) (5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5233345357983873385798445033778987122590151097388177199936144252213672902168327850238161357982923580396688352306391342819964 : Int) * 5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245 = (5233345357983873385798445033778987122590151097388177199936144252213672902168327850238161357982923580396688352306391342819964 : Int) * 5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P04LogY ^ 2) * q11EdgeS005G034082P04LogH1)) = q11EdgeS005G034082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P04LogY ^ 2) 0 5 q11EdgeS005G034082P04LogH1 q11EdgeS005G034082P04LogH0 q11EdgeS005G034082P04LogH1_exact hBridge32
theorem q11EdgeS005G034082P04LogP0_exact : (q11EdgeS005G034082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P04LogP0 := by
  have hBridge1 : q11EdgeS005G034082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082P04LogP1_exact : (q11EdgeS005G034082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P04LogP1 := by
  have hBridge1 : q11EdgeS005G034082P04LogP1 = N3.frac (38132828314887651062641) (4015001913464362959106929) := by simp only [q11EdgeS005G034082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge10 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (38132828314887651062641 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 1 * 4015001913464362959106929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P04LogP0 * (q11EdgeS005G034082P04LogY ^ 2)) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38132828314887651062641 : Int) * 4015001913464362959106929 = (38132828314887651062641 : Int) * 4015001913464362959106929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P04LogP0 * (q11EdgeS005G034082P04LogY ^ 2)) = q11EdgeS005G034082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P04LogY ^ 2) 0 q11EdgeS005G034082P04LogP0 q11EdgeS005G034082P04LogP1 q11EdgeS005G034082P04LogP0_exact hBridge19
theorem q11EdgeS005G034082P04LogP2_exact : (q11EdgeS005G034082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P04LogP2 := by
  have hBridge1 : q11EdgeS005G034082P04LogP2 = N3.frac (1454112595292697373745645749243555696505894881) (16120240365122495907496954370900897414697255811041) := by simp only [q11EdgeS005G034082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P04LogP1 = N3.frac (38132828314887651062641) (4015001913464362959106929) := by simp only [q11EdgeS005G034082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge10 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge9.trans hBridge8
  have hInt11 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16120240365122495907496954370900897414697255811041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38132828314887651062641 : Int) * (38132828314887651062641 : Int) * (16120240365122495907496954370900897414697255811041 : Int) = (1454112595292697373745645749243555696505894881 : Int) * 4015001913464362959106929 * 4015001913464362959106929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P04LogP1 * (q11EdgeS005G034082P04LogY ^ 2)) = N3.frac (1454112595292697373745645749243555696505894881) (16120240365122495907496954370900897414697255811041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16120240365122495907496954370900897414697255811041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16120240365122495907496954370900897414697255811041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1454112595292697373745645749243555696505894881 : Int) * 16120240365122495907496954370900897414697255811041 = (1454112595292697373745645749243555696505894881 : Int) * 16120240365122495907496954370900897414697255811041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P04LogP1 * (q11EdgeS005G034082P04LogY ^ 2)) = q11EdgeS005G034082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P04LogY ^ 2) 1 q11EdgeS005G034082P04LogP1 q11EdgeS005G034082P04LogP2 q11EdgeS005G034082P04LogP1_exact hBridge19
theorem q11EdgeS005G034082P04LogP3_exact : (q11EdgeS005G034082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P04LogP3 := by
  have hBridge1 : q11EdgeS005G034082P04LogP3 = N3.frac (55449425946812138121412625659200957129518766022029187115840292240721) (64722795911472282065398186619913674033478502450350311378684106496937803089) := by simp only [q11EdgeS005G034082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P04LogP2 = N3.frac (1454112595292697373745645749243555696505894881) (16120240365122495907496954370900897414697255811041) := by simp only [q11EdgeS005G034082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge10 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge9.trans hBridge8
  have hInt11 : (16120240365122495907496954370900897414697255811041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (64722795911472282065398186619913674033478502450350311378684106496937803089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1454112595292697373745645749243555696505894881 : Int) * (38132828314887651062641 : Int) * (64722795911472282065398186619913674033478502450350311378684106496937803089 : Int) = (55449425946812138121412625659200957129518766022029187115840292240721 : Int) * 16120240365122495907496954370900897414697255811041 * 4015001913464362959106929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P04LogP2 * (q11EdgeS005G034082P04LogY ^ 2)) = N3.frac (55449425946812138121412625659200957129518766022029187115840292240721) (64722795911472282065398186619913674033478502450350311378684106496937803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64722795911472282065398186619913674033478502450350311378684106496937803089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (64722795911472282065398186619913674033478502450350311378684106496937803089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55449425946812138121412625659200957129518766022029187115840292240721 : Int) * 64722795911472282065398186619913674033478502450350311378684106496937803089 = (55449425946812138121412625659200957129518766022029187115840292240721 : Int) * 64722795911472282065398186619913674033478502450350311378684106496937803089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P04LogP2 * (q11EdgeS005G034082P04LogY ^ 2)) = q11EdgeS005G034082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P04LogY ^ 2) 2 q11EdgeS005G034082P04LogP2 q11EdgeS005G034082P04LogP3 q11EdgeS005G034082P04LogP2_exact hBridge19
theorem q11EdgeS005G034082P04LogP4_exact : (q11EdgeS005G034082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P04LogP4 := by
  have hBridge1 : q11EdgeS005G034082P04LogP4 = N3.frac (2114443439788863900459603373364130355286837038874157351913723946217493313945513982622004161) (259862149429324660170174425176073158240302898078359979417021598974791637708952784761978442697503681) := by simp only [q11EdgeS005G034082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P04LogP3 = N3.frac (55449425946812138121412625659200957129518766022029187115840292240721) (64722795911472282065398186619913674033478502450350311378684106496937803089) := by simp only [q11EdgeS005G034082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge10 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge9.trans hBridge8
  have hInt11 : (64722795911472282065398186619913674033478502450350311378684106496937803089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (259862149429324660170174425176073158240302898078359979417021598974791637708952784761978442697503681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (55449425946812138121412625659200957129518766022029187115840292240721 : Int) * (38132828314887651062641 : Int) * (259862149429324660170174425176073158240302898078359979417021598974791637708952784761978442697503681 : Int) = (2114443439788863900459603373364130355286837038874157351913723946217493313945513982622004161 : Int) * 64722795911472282065398186619913674033478502450350311378684106496937803089 * 4015001913464362959106929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P04LogP3 * (q11EdgeS005G034082P04LogY ^ 2)) = N3.frac (2114443439788863900459603373364130355286837038874157351913723946217493313945513982622004161) (259862149429324660170174425176073158240302898078359979417021598974791637708952784761978442697503681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (259862149429324660170174425176073158240302898078359979417021598974791637708952784761978442697503681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (259862149429324660170174425176073158240302898078359979417021598974791637708952784761978442697503681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2114443439788863900459603373364130355286837038874157351913723946217493313945513982622004161 : Int) * 259862149429324660170174425176073158240302898078359979417021598974791637708952784761978442697503681 = (2114443439788863900459603373364130355286837038874157351913723946217493313945513982622004161 : Int) * 259862149429324660170174425176073158240302898078359979417021598974791637708952784761978442697503681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P04LogP3 * (q11EdgeS005G034082P04LogY ^ 2)) = q11EdgeS005G034082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P04LogY ^ 2) 3 q11EdgeS005G034082P04LogP3 q11EdgeS005G034082P04LogP4 q11EdgeS005G034082P04LogP3_exact hBridge19
theorem q11EdgeS005G034082P04LogP5_exact : (q11EdgeS005G034082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P04LogP5 := by
  have hBridge1 : q11EdgeS005G034082P04LogP5 = N3.frac (80629708671009231491561317470950714426728837612387591921863358181201901899938672522438312341055960554940773649201) (1043347027195700725550213382970228988370989858354653954807402347143995463083776681897781488047181192206580097121753450105649) := by simp only [q11EdgeS005G034082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P04LogP4 = N3.frac (2114443439788863900459603373364130355286837038874157351913723946217493313945513982622004161) (259862149429324660170174425176073158240302898078359979417021598974791637708952784761978442697503681) := by simp only [q11EdgeS005G034082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge10 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge9.trans hBridge8
  have hInt11 : (259862149429324660170174425176073158240302898078359979417021598974791637708952784761978442697503681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1043347027195700725550213382970228988370989858354653954807402347143995463083776681897781488047181192206580097121753450105649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2114443439788863900459603373364130355286837038874157351913723946217493313945513982622004161 : Int) * (38132828314887651062641 : Int) * (1043347027195700725550213382970228988370989858354653954807402347143995463083776681897781488047181192206580097121753450105649 : Int) = (80629708671009231491561317470950714426728837612387591921863358181201901899938672522438312341055960554940773649201 : Int) * 259862149429324660170174425176073158240302898078359979417021598974791637708952784761978442697503681 * 4015001913464362959106929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P04LogP4 * (q11EdgeS005G034082P04LogY ^ 2)) = N3.frac (80629708671009231491561317470950714426728837612387591921863358181201901899938672522438312341055960554940773649201) (1043347027195700725550213382970228988370989858354653954807402347143995463083776681897781488047181192206580097121753450105649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1043347027195700725550213382970228988370989858354653954807402347143995463083776681897781488047181192206580097121753450105649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1043347027195700725550213382970228988370989858354653954807402347143995463083776681897781488047181192206580097121753450105649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80629708671009231491561317470950714426728837612387591921863358181201901899938672522438312341055960554940773649201 : Int) * 1043347027195700725550213382970228988370989858354653954807402347143995463083776681897781488047181192206580097121753450105649 = (80629708671009231491561317470950714426728837612387591921863358181201901899938672522438312341055960554940773649201 : Int) * 1043347027195700725550213382970228988370989858354653954807402347143995463083776681897781488047181192206580097121753450105649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P04LogP4 * (q11EdgeS005G034082P04LogY ^ 2)) = q11EdgeS005G034082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P04LogY ^ 2) 4 q11EdgeS005G034082P04LogP4 q11EdgeS005G034082P04LogP5 q11EdgeS005G034082P04LogP4_exact hBridge19
theorem q11EdgeS005G034082P04LogP6_exact : (q11EdgeS005G034082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P04LogP6 := by
  have hBridge1 : q11EdgeS005G034082P04LogP6 = N3.frac (3074638837831003180159045455126817440467393057615385704220503315725864504650976475679260276674667633173821673801957154069645919010599841) (4189040310598093151383607825449624082837393543772687716886815526783254292501615914982303240738759825110699847889158206959953005671187006921737941921) := by simp only [q11EdgeS005G034082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P04LogP5 = N3.frac (80629708671009231491561317470950714426728837612387591921863358181201901899938672522438312341055960554940773649201) (1043347027195700725550213382970228988370989858354653954807402347143995463083776681897781488047181192206580097121753450105649) := by simp only [q11EdgeS005G034082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge10 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge9.trans hBridge8
  have hInt11 : (1043347027195700725550213382970228988370989858354653954807402347143995463083776681897781488047181192206580097121753450105649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4189040310598093151383607825449624082837393543772687716886815526783254292501615914982303240738759825110699847889158206959953005671187006921737941921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (80629708671009231491561317470950714426728837612387591921863358181201901899938672522438312341055960554940773649201 : Int) * (38132828314887651062641 : Int) * (4189040310598093151383607825449624082837393543772687716886815526783254292501615914982303240738759825110699847889158206959953005671187006921737941921 : Int) = (3074638837831003180159045455126817440467393057615385704220503315725864504650976475679260276674667633173821673801957154069645919010599841 : Int) * 1043347027195700725550213382970228988370989858354653954807402347143995463083776681897781488047181192206580097121753450105649 * 4015001913464362959106929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P04LogP5 * (q11EdgeS005G034082P04LogY ^ 2)) = N3.frac (3074638837831003180159045455126817440467393057615385704220503315725864504650976475679260276674667633173821673801957154069645919010599841) (4189040310598093151383607825449624082837393543772687716886815526783254292501615914982303240738759825110699847889158206959953005671187006921737941921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4189040310598093151383607825449624082837393543772687716886815526783254292501615914982303240738759825110699847889158206959953005671187006921737941921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4189040310598093151383607825449624082837393543772687716886815526783254292501615914982303240738759825110699847889158206959953005671187006921737941921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3074638837831003180159045455126817440467393057615385704220503315725864504650976475679260276674667633173821673801957154069645919010599841 : Int) * 4189040310598093151383607825449624082837393543772687716886815526783254292501615914982303240738759825110699847889158206959953005671187006921737941921 = (3074638837831003180159045455126817440467393057615385704220503315725864504650976475679260276674667633173821673801957154069645919010599841 : Int) * 4189040310598093151383607825449624082837393543772687716886815526783254292501615914982303240738759825110699847889158206959953005671187006921737941921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P04LogP5 * (q11EdgeS005G034082P04LogY ^ 2)) = q11EdgeS005G034082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P04LogY ^ 2) 5 q11EdgeS005G034082P04LogP5 q11EdgeS005G034082P04LogP6 q11EdgeS005G034082P04LogP5_exact hBridge19
def q11EdgeS005G034082P04LogPositive : QI := ⟨((-214989406739 : Rat) / 1099511627776), ((-13436837921 : Rat) / 68719476736)⟩
theorem q11EdgeS005G034082P04LogPositive_exact : logPos q11EdgeS005G034082P04LogArgument q11EdgeS005G034082P04LogK = q11EdgeS005G034082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082P04LogArgument q11EdgeS005G034082P04LogK q11EdgeS005G034082P04LogDown q11EdgeS005G034082P04LogUp q11EdgeS005G034082P04LogY q11EdgeS005G034082P04LogH0 q11EdgeS005G034082P04LogP6 q11EdgeS005G034082P04LogPositive
    q11EdgeS005G034082P04LogDown_exact q11EdgeS005G034082P04LogUp_exact q11EdgeS005G034082P04LogY_exact q11EdgeS005G034082P04LogH0_exact q11EdgeS005G034082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P04LogDown = N3.frac (904235340647) (1099511627776) := by simp only [q11EdgeS005G034082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P04LogUp = N3.frac (113029417581) (137438953472) := by simp only [q11EdgeS005G034082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P04LogY = N3.frac (-195276287129) (2003746968423) := by simp only [q11EdgeS005G034082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082P04LogH0 = N3.frac (5233345357983873385798445033778987122590151097388177199936144252213672902168327850238161357982923580396688352306391342819964) (5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245) := by simp only [q11EdgeS005G034082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P04LogP6 = N3.frac (3074638837831003180159045455126817440467393057615385704220503315725864504650976475679260276674667633173821673801957154069645919010599841) (4189040310598093151383607825449624082837393543772687716886815526783254292501615914982303240738759825110699847889158206959953005671187006921737941921) := by simp only [q11EdgeS005G034082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (904235340647 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2003746968423 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-195276287129 : Int) * 1 < (0 : Int) * 2003746968423 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G034082P04LogY) = N3.frac (195276287129) (2003746968423) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-195276287129) (2003746968423))
  have hInt18 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-195276287129 : Int) * (5233345357983873385798445033778987122590151097388177199936144252213672902168327850238161357982923580396688352306391342819964 : Int) * (10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635 : Int) = (-1021948250770878151836758543337949593277707867881068132864661745460440183503509115972914508374505941364408430405712785242351162617443356 : Int) * 2003746968423 * 5216735135978503627751066914851144941854949291773269774037011735719977315418883409488907440235905961032900485608767250528245 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogH0) = N3.frac (-1021948250770878151836758543337949593277707867881068132864661745460440183503509115972914508374505941364408430405712785242351162617443356) (10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1021948250770878151836758543337949593277707867881068132864661745460440183503509115972914508374505941364408430405712785242351162617443356 : Int) * (10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635 : Int) = (-2043896501541756303673517086675899186555415735762136265729323490920880367007018231945829016749011882728816860811425570484702325234886712 : Int) * 1 * 10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogH0)) = N3.frac (-2043896501541756303673517086675899186555415735762136265729323490920880367007018231945829016749011882728816860811425570484702325234886712) (10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4189040310598093151383607825449624082837393543772687716886815526783254292501615914982303240738759825110699847889158206959953005671187006921737941921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8393776822962671470049462588181023602890399137397515762938645915210391549602414590474519424324378350478270490587787992925436254080187891479339518342658994960583 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (195276287129 : Int) * (3074638837831003180159045455126817440467393057615385704220503315725864504650976475679260276674667633173821673801957154069645919010599841 : Int) * (8393776822962671470049462588181023602890399137397515762938645915210391549602414590474519424324378350478270490587787992925436254080187891479339518342658994960583 : Int) = (600404056514261844586849876181906887612675510681003298825444872610580458061973438194967715098246378056294046739594362300259867344076974145637746489 : Int) * 2003746968423 * 4189040310598093151383607825449624082837393543772687716886815526783254292501615914982303240738759825110699847889158206959953005671187006921737941921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G034082P04LogY) * q11EdgeS005G034082P04LogP6) = N3.frac (600404056514261844586849876181906887612675510681003298825444872610580458061973438194967715098246378056294046739594362300259867344076974145637746489) (8393776822962671470049462588181023602890399137397515762938645915210391549602414590474519424324378350478270490587787992925436254080187891479339518342658994960583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2003746968423 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-195276287129 : Int) * (-195276287129 : Int) * (4015001913464362959106929 : Int) = (38132828314887651062641 : Int) * 2003746968423 * 2003746968423 := by decide +kernel
  have hBridge37 : (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) = N3.frac (38132828314887651062641) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G034082P04LogY ^ 2) = (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogY) := pow_two q11EdgeS005G034082P04LogY
  have hBridge39 : (q11EdgeS005G034082P04LogY ^ 2) = N3.frac (38132828314887651062641) (4015001913464362959106929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4015001913464362959106929 - (38132828314887651062641 : Int) * 1) * (4015001913464362959106929 : Int) = (3976869085149475308044288 : Int) * 1 * 4015001913464362959106929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G034082P04LogY ^ 2)) = N3.frac (3976869085149475308044288) (4015001913464362959106929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8393776822962671470049462588181023602890399137397515762938645915210391549602414590474519424324378350478270490587787992925436254080187891479339518342658994960583 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4015001913464362959106929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (8314056200805523480439546376825899645158651557817821389183909736388231439939772982556929315869436946896748900068482690873066619046606018910315383193871136587776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3976869085149475308044288 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (600404056514261844586849876181906887612675510681003298825444872610580458061973438194967715098246378056294046739594362300259867344076974145637746489 : Int) * 4015001913464362959106929 * (8314056200805523480439546376825899645158651557817821389183909736388231439939772982556929315869436946896748900068482690873066619046606018910315383193871136587776 : Int) = (600404056514261844586849876181906887612675510681003298825444872610580458061973438194967715098246378056294046739594362300259867344076974145637746489 : Int) * 8393776822962671470049462588181023602890399137397515762938645915210391549602414590474519424324378350478270490587787992925436254080187891479339518342658994960583 * (3976869085149475308044288 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G034082P04LogY) * q11EdgeS005G034082P04LogP6) / ((1 : Rat) - (q11EdgeS005G034082P04LogY ^ 2))) = N3.frac (600404056514261844586849876181906887612675510681003298825444872610580458061973438194967715098246378056294046739594362300259867344076974145637746489) (8314056200805523480439546376825899645158651557817821389183909736388231439939772982556929315869436946896748900068482690873066619046606018910315383193871136587776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8314056200805523480439546376825899645158651557817821389183909736388231439939772982556929315869436946896748900068482690873066619046606018910315383193871136587776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4157028100402761740219773188412949822579325778908910694591954868194115719969886491278464657934718473448374450034241345436533309523303009455157691596935568293888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (600404056514261844586849876181906887612675510681003298825444872610580458061973438194967715098246378056294046739594362300259867344076974145637746489 : Int) * (4157028100402761740219773188412949822579325778908910694591954868194115719969886491278464657934718473448374450034241345436533309523303009455157691596935568293888 : Int) = (600404056514261844586849876181906887612675510681003298825444872610580458061973438194967715098246378056294046739594362300259867344076974145637746489 : Int) * 1 * 8314056200805523480439546376825899645158651557817821389183909736388231439939772982556929315869436946896748900068482690873066619046606018910315383193871136587776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G034082P04LogY) * q11EdgeS005G034082P04LogP6) / ((1 : Rat) - (q11EdgeS005G034082P04LogY ^ 2)))) = N3.frac (600404056514261844586849876181906887612675510681003298825444872610580458061973438194967715098246378056294046739594362300259867344076974145637746489) (4157028100402761740219773188412949822579325778908910694591954868194115719969886491278464657934718473448374450034241345436533309523303009455157691596935568293888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G034082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G034082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G034082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G034082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((113029417581 : Int) * 1099511627776 - (904235340647 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G034082P04LogUp - q11EdgeS005G034082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (904235340647 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (904235340647 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (904235340647 : Int) = (1 : Int) * 1099511627776 * (904235340647 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P04LogUp - q11EdgeS005G034082P04LogDown) / q11EdgeS005G034082P04LogDown) = N3.frac (1) (904235340647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4157028100402761740219773188412949822579325778908910694591954868194115719969886491278464657934718473448374450034241345436533309523303009455157691596935568293888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (20785140502013808701098865942064749112896628894544553472959774340970578599849432456392323289673592367241872250171206727182666547616515047275788457984677841469440 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-2043896501541756303673517086675899186555415735762136265729323490920880367007018231945829016749011882728816860811425570484702325234886712 : Int) * 4157028100402761740219773188412949822579325778908910694591954868194115719969886491278464657934718473448374450034241345436533309523303009455157691596935568293888 - (600404056514261844586849876181906887612675510681003298825444872610580458061973438194967715098246378056294046739594362300259867344076974145637746489 : Int) * 10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635) * (20785140502013808701098865942064749112896628894544553472959774340970578599849432456392323289673592367241872250171206727182666547616515047275788457984677841469440 : Int) = (-4064154405116290790213410620139669594750967499786558916594179893579537862816712332246388791931383646461586130764299662757085947238065966060983324971383168082973 : Int) * 10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635 * 4157028100402761740219773188412949822579325778908910694591954868194115719969886491278464657934718473448374450034241345436533309523303009455157691596935568293888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P04LogY) * q11EdgeS005G034082P04LogP6) / ((1 : Rat) - (q11EdgeS005G034082P04LogY ^ 2))))) = N3.frac (-4064154405116290790213410620139669594750967499786558916594179893579537862816712332246388791931383646461586130764299662757085947238065966060983324971383168082973) (20785140502013808701098865942064749112896628894544553472959774340970578599849432456392323289673592367241872250171206727182666547616515047275788457984677841469440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G034082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (20785140502013808701098865942064749112896628894544553472959774340970578599849432456392323289673592367241872250171206727182666547616515047275788457984677841469440 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (20785140502013808701098865942064749112896628894544553472959774340970578599849432456392323289673592367241872250171206727182666547616515047275788457984677841469440 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4064154405116290790213410620139669594750967499786558916594179893579537862816712332246388791931383646461586130764299662757085947238065966060983324971383168082973 : Int) * 1 + (0 : Int) * 20785140502013808701098865942064749112896628894544553472959774340970578599849432456392323289673592367241872250171206727182666547616515047275788457984677841469440) * (20785140502013808701098865942064749112896628894544553472959774340970578599849432456392323289673592367241872250171206727182666547616515047275788457984677841469440 : Int) = (-4064154405116290790213410620139669594750967499786558916594179893579537862816712332246388791931383646461586130764299662757085947238065966060983324971383168082973 : Int) * 20785140502013808701098865942064749112896628894544553472959774340970578599849432456392323289673592367241872250171206727182666547616515047275788457984677841469440 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P04LogY) * q11EdgeS005G034082P04LogP6) / ((1 : Rat) - (q11EdgeS005G034082P04LogY ^ 2))))) + ((q11EdgeS005G034082P04LogK : Rat) * L2.lo)) = N3.frac (-4064154405116290790213410620139669594750967499786558916594179893579537862816712332246388791931383646461586130764299662757085947238065966060983324971383168082973) (20785140502013808701098865942064749112896628894544553472959774340970578599849432456392323289673592367241872250171206727182666547616515047275788457984677841469440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4157028100402761740219773188412949822579325778908910694591954868194115719969886491278464657934718473448374450034241345436533309523303009455157691596935568293888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-2043896501541756303673517086675899186555415735762136265729323490920880367007018231945829016749011882728816860811425570484702325234886712 : Int) * 4157028100402761740219773188412949822579325778908910694591954868194115719969886491278464657934718473448374450034241345436533309523303009455157691596935568293888 + (600404056514261844586849876181906887612675510681003298825444872610580458061973438194967715098246378056294046739594362300259867344076974145637746489 : Int) * 10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635) * (6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480 : Int) = (-1354718135036762249882756000564600365329716143636810720495789953530427804696868842555256352516477989770201222327912240763230001205021122462514185076642263539361 : Int) * 10453017213782673319802108023936797153552425249589080203592800499646977807008917686131088395219145621372588717801211917876175864084607635 * 4157028100402761740219773188412949822579325778908910694591954868194115719969886491278464657934718473448374450034241345436533309523303009455157691596935568293888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P04LogY) * q11EdgeS005G034082P04LogP6) / ((1 : Rat) - (q11EdgeS005G034082P04LogY ^ 2))))) = N3.frac (-1354718135036762249882756000564600365329716143636810720495789953530427804696868842555256352516477989770201222327912240763230001205021122462514185076642263539361) (6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (904235340647 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1354718135036762249882756000564600365329716143636810720495789953530427804696868842555256352516477989770201222327912240763230001205021122462514185076642263539361 : Int) * 904235340647 + (1 : Int) * 6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480) * (6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480 : Int) = (-1354718135029100107234824843681826724257986184563446486824371118430583179656307992767294137938593997462770591382315335432232279056081412491094378225345511759521 : Int) * 6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480 * 904235340647 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P04LogY) * q11EdgeS005G034082P04LogP6) / ((1 : Rat) - (q11EdgeS005G034082P04LogY ^ 2))))) + ((q11EdgeS005G034082P04LogUp - q11EdgeS005G034082P04LogDown) / q11EdgeS005G034082P04LogDown)) = N3.frac (-1354718135029100107234824843681826724257986184563446486824371118430583179656307992767294137938593997462770591382315335432232279056081412491094378225345511759521) (6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G034082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1354718135029100107234824843681826724257986184563446486824371118430583179656307992767294137938593997462770591382315335432232279056081412491094378225345511759521 : Int) * 1 + (0 : Int) * 6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480) * (6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480 : Int) = (-1354718135029100107234824843681826724257986184563446486824371118430583179656307992767294137938593997462770591382315335432232279056081412491094378225345511759521 : Int) * 6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P04LogY) * q11EdgeS005G034082P04LogP6) / ((1 : Rat) - (q11EdgeS005G034082P04LogY ^ 2))))) + ((q11EdgeS005G034082P04LogUp - q11EdgeS005G034082P04LogDown) / q11EdgeS005G034082P04LogDown)) + ((q11EdgeS005G034082P04LogK : Rat) * L2.hi)) = N3.frac (-1354718135029100107234824843681826724257986184563446486824371118430583179656307992767294137938593997462770591382315335432232279056081412491094378225345511759521) (6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20785140502013808701098865942064749112896628894544553472959774340970578599849432456392323289673592367241872250171206727182666547616515047275788457984677841469440 : Nat) := by decide +kernel
  have hInt114 : (-214989406739 : Int) * 20785140502013808701098865942064749112896628894544553472959774340970578599849432456392323289673592367241872250171206727182666547616515047275788457984677841469440 ≤ (-4064154405116290790213410620139669594750967499786558916594179893579537862816712332246388791931383646461586130764299662757085947238065966060983324971383168082973 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-4064154405116290790213410620139669594750967499786558916594179893579537862816712332246388791931383646461586130764299662757085947238065966060983324971383168082973 : Int) * 1099511627776 < ((-214989406739 : Int)+1) * 20785140502013808701098865942064749112896628894544553472959774340970578599849432456392323289673592367241872250171206727182666547616515047275788457984677841469440 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P04LogY) * q11EdgeS005G034082P04LogP6) / ((1 : Rat) - (q11EdgeS005G034082P04LogY ^ 2))))) + ((q11EdgeS005G034082P04LogK : Rat) * L2.lo))) = N3.frac (-214989406739) 1099511627776 := root129_rdn_cert (-214989406739 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480 : Nat) := by decide +kernel
  have hInt118 : ((-214989406736 : Int)-1) * 6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480 < (-1354718135029100107234824843681826724257986184563446486824371118430583179656307992767294137938593997462770591382315335432232279056081412491094378225345511759521 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-1354718135029100107234824843681826724257986184563446486824371118430583179656307992767294137938593997462770591382315335432232279056081412491094378225345511759521 : Int) * 1099511627776 ≤ (-214989406736 : Int) * 6928380167337936233699621980688249704298876298181517824319924780323526199949810818797441096557864122413957416723735575727555515872171682425262819328225947156480 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P04LogY) * q11EdgeS005G034082P04LogP6) / ((1 : Rat) - (q11EdgeS005G034082P04LogY ^ 2))))) + ((q11EdgeS005G034082P04LogUp - q11EdgeS005G034082P04LogDown) / q11EdgeS005G034082P04LogDown)) + ((q11EdgeS005G034082P04LogK : Rat) * L2.hi))) = N3.frac (-214989406736) 1099511627776 := root129_rup_cert (-214989406736 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G034082P04LogPositive.lo = N3.frac (-214989406739) (1099511627776) := by simp only [q11EdgeS005G034082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G034082P04LogPositive.hi = N3.frac (-13436837921) (68719476736) := by simp only [q11EdgeS005G034082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-214989406739 : Int) * 1099511627776 = (-214989406739 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P04LogY) * q11EdgeS005G034082P04LogP6) / ((1 : Rat) - (q11EdgeS005G034082P04LogY ^ 2))))) + ((q11EdgeS005G034082P04LogK : Rat) * L2.lo))) = q11EdgeS005G034082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-214989406736 : Int) * 68719476736 = (-13436837921 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G034082P04LogY * q11EdgeS005G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P04LogY) * q11EdgeS005G034082P04LogP6) / ((1 : Rat) - (q11EdgeS005G034082P04LogY ^ 2))))) + ((q11EdgeS005G034082P04LogUp - q11EdgeS005G034082P04LogDown) / q11EdgeS005G034082P04LogDown)) + ((q11EdgeS005G034082P04LogK : Rat) * L2.hi))) = q11EdgeS005G034082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G034082P04LogValue : QI := ⟨((-214989406739 : Rat) / 1099511627776), ((-13436837921 : Rat) / 68719476736)⟩
theorem q11EdgeS005G034082P04LogValue_exact : logI q11EdgeS005G034082P04LogArgument = q11EdgeS005G034082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082P04LogArgument q11EdgeS005G034082P04LogK q11EdgeS005G034082P04LogPositive q11EdgeS005G034082P04LogValue q11EdgeS005G034082P04LogK_exact q11EdgeS005G034082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P04LogArgument = N3.frac (62674433541424412822783453966080249254273003161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 76209439451589562229298702971681882604025000000 < (62674433541424412822783453966080249254273003161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P04LogPositive.lo = N3.frac (-214989406739) (1099511627776) := by simp only [q11EdgeS005G034082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082P04LogPositive.hi = N3.frac (-13436837921) (68719476736) := by simp only [q11EdgeS005G034082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082P04LogValue.lo = N3.frac (-214989406739) (1099511627776) := by simp only [q11EdgeS005G034082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082P04LogValue.hi = N3.frac (-13436837921) (68719476736) := by simp only [q11EdgeS005G034082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-214989406739 : Int) * 1099511627776 = (-214989406739 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P04LogPositive.lo = q11EdgeS005G034082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-13436837921 : Int) * 68719476736 = (-13436837921 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082P04LogPositive.hi = q11EdgeS005G034082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082P04AtanMagnitude : Rat := ((235726726977371442509381 : Rat) / 84305063489450000000000)
def q11EdgeS005G034082P04AtanReduced : Rat := ((84305063489450000000000 : Rat) / 235726726977371442509381)
def q11EdgeS005G034082P04AtanRatio : Rat := ((101493526980428557490619 : Rat) / 1027211971398935770037524)
def q11EdgeS005G034082P04AtanDown : Rat := ((1697454435 : Rat) / 17179869184)
def q11EdgeS005G034082P04AtanUp : Rat := ((108637083841 : Rat) / 1099511627776)
def q11EdgeS005G034082P04AtanIndex : Nat := 1
theorem q11EdgeS005G034082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082P04AtanArgument = q11EdgeS005G034082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082P04AtanArgument = N3.frac (-235726726977371442509381) (84305063489450000000000) := by simp only [q11EdgeS005G034082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-235726726977371442509381 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G034082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G034082P04AtanArgument) = N3.frac (235726726977371442509381) (84305063489450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-235726726977371442509381) (84305063489450000000000))
  have hBridge8 : q11EdgeS005G034082P04AtanMagnitude = N3.frac (235726726977371442509381) (84305063489450000000000) := by simp only [q11EdgeS005G034082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (235726726977371442509381 : Int) * 84305063489450000000000 = (235726726977371442509381 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G034082P04AtanArgument) = q11EdgeS005G034082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G034082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082P04AtanMagnitude = q11EdgeS005G034082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G034082P04AtanMagnitude = N3.frac (235726726977371442509381) (84305063489450000000000) := by simp only [q11EdgeS005G034082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 84305063489450000000000 < (235726726977371442509381 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235726726977371442509381 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (235726726977371442509381 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 84305063489450000000000 * (235726726977371442509381 : Int) = (84305063489450000000000 : Int) * 1 * (235726726977371442509381 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082P04AtanMagnitude) = N3.frac (84305063489450000000000) (235726726977371442509381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082P04AtanReduced = N3.frac (84305063489450000000000) (235726726977371442509381) := by simp only [q11EdgeS005G034082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (235726726977371442509381 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (235726726977371442509381 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (84305063489450000000000 : Int) * 235726726977371442509381 = (84305063489450000000000 : Int) * 235726726977371442509381 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082P04AtanMagnitude) = q11EdgeS005G034082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082P04AtanIndex_exact : atIdx q11EdgeS005G034082P04AtanReduced = q11EdgeS005G034082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G034082P04AtanReduced = N3.frac (84305063489450000000000) (235726726977371442509381) := by simp only [q11EdgeS005G034082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (235726726977371442509381 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 235726726977371442509381 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (235726726977371442509381 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (84305063489450000000000 : Int) * 8 < (3 : Int) * 235726726977371442509381 := by decide +kernel
  have hBridge25 : q11EdgeS005G034082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G034082P04AtanIndex]
theorem q11EdgeS005G034082P04AtanRatio_exact : (q11EdgeS005G034082P04AtanReduced - (q11EdgeS005G034082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082P04AtanReduced * ((q11EdgeS005G034082P04AtanIndex : Rat) / 4)) = q11EdgeS005G034082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G034082P04AtanReduced = N3.frac (84305063489450000000000) (235726726977371442509381) := by simp only [q11EdgeS005G034082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G034082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G034082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G034082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (235726726977371442509381 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (942906907909485770037524 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((84305063489450000000000 : Int) * 4 - (1 : Int) * 235726726977371442509381) * (942906907909485770037524 : Int) = (101493526980428557490619 : Int) * 235726726977371442509381 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082P04AtanReduced - ((q11EdgeS005G034082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (101493526980428557490619) (942906907909485770037524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (235726726977371442509381 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (235726726977371442509381 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84305063489450000000000 : Int) * (1 : Int) * (235726726977371442509381 : Int) = (21076265872362500000000 : Int) * 235726726977371442509381 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P04AtanReduced * ((q11EdgeS005G034082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (21076265872362500000000) (235726726977371442509381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (235726726977371442509381 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (235726726977371442509381 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 235726726977371442509381 + (21076265872362500000000 : Int) * 1) * (235726726977371442509381 : Int) = (256802992849733942509381 : Int) * 1 * 235726726977371442509381 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082P04AtanReduced * ((q11EdgeS005G034082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (256802992849733942509381) (235726726977371442509381) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (942906907909485770037524 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (235726726977371442509381 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1027211971398935770037524 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (256802992849733942509381 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (101493526980428557490619 : Int) * 235726726977371442509381 * (1027211971398935770037524 : Int) = (101493526980428557490619 : Int) * 942906907909485770037524 * (256802992849733942509381 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082P04AtanReduced - ((q11EdgeS005G034082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P04AtanReduced * ((q11EdgeS005G034082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (101493526980428557490619) (1027211971398935770037524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082P04AtanRatio = N3.frac (101493526980428557490619) (1027211971398935770037524) := by simp only [q11EdgeS005G034082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1027211971398935770037524 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1027211971398935770037524 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (101493526980428557490619 : Int) * 1027211971398935770037524 = (101493526980428557490619 : Int) * 1027211971398935770037524 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082P04AtanReduced - ((q11EdgeS005G034082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P04AtanReduced * ((q11EdgeS005G034082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082P04AtanDown_exact : rdn q11EdgeS005G034082P04AtanRatio = q11EdgeS005G034082P04AtanDown := by
  have hBridge1 : q11EdgeS005G034082P04AtanRatio = N3.frac (101493526980428557490619) (1027211971398935770037524) := by simp only [q11EdgeS005G034082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1027211971398935770037524 : Nat) := by decide +kernel
  have hInt3 : (108637083840 : Int) * 1027211971398935770037524 ≤ (101493526980428557490619 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (101493526980428557490619 : Int) * 1099511627776 < ((108637083840 : Int)+1) * 1027211971398935770037524 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082P04AtanRatio) = N3.frac (108637083840) 1099511627776 := root129_rdn_cert (108637083840 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (108637083840 : Int) * 17179869184 = (1697454435 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082P04AtanRatio) = q11EdgeS005G034082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082P04AtanUp_exact : rup q11EdgeS005G034082P04AtanRatio = q11EdgeS005G034082P04AtanUp := by
  have hBridge1 : q11EdgeS005G034082P04AtanRatio = N3.frac (101493526980428557490619) (1027211971398935770037524) := by simp only [q11EdgeS005G034082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1027211971398935770037524 : Nat) := by decide +kernel
  have hInt3 : ((108637083841 : Int)-1) * 1027211971398935770037524 < (101493526980428557490619 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (101493526980428557490619 : Int) * 1099511627776 ≤ (108637083841 : Int) * 1027211971398935770037524 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082P04AtanRatio) = N3.frac (108637083841) 1099511627776 := root129_rup_cert (108637083841 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P04AtanUp = N3.frac (108637083841) (1099511627776) := by simp only [q11EdgeS005G034082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (108637083841 : Int) * 1099511627776 = (108637083841 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082P04AtanRatio) = q11EdgeS005G034082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082P04AtanH0 : Rat := ((171902400755376330063373874633423351879137130677926616396490269202030240779054419563486937237416088738977 : Rat) / (77 * 2 ^ 340))
def q11EdgeS005G034082P04AtanH1 : Rat := ((580919454890160860300252951097354566354638462104724797478728210770805375554230220597 : Rat) / (231 * 2 ^ 272))
def q11EdgeS005G034082P04AtanH2 : Rat := ((1966046593139681130069460564802466333802893664722264519214670357 : Rat) / (385 * 2 ^ 204))
def q11EdgeS005G034082P04AtanH3 : Rat := ((951017403278614522807648688795261861599671 : Rat) / (77 * 2 ^ 136))
def q11EdgeS005G034082P04AtanH4 : Rat := ((3220694792942770561391 : Rat) / (99 * 2 ^ 68))
def q11EdgeS005G034082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P04AtanP1 : Rat := ((2881351558901169225 : Rat) / (1 * 2 ^ 68))
def q11EdgeS005G034082P04AtanP2 : Rat := ((8302186805982198065762911072087100625 : Rat) / (1 * 2 ^ 136))
def q11EdgeS005G034082P04AtanP3 : Rat := ((23921518895705525366802753070893679302123175352728265625 : Rat) / (1 * 2 ^ 204))
def q11EdgeS005G034082P04AtanP4 : Rat := ((68926305761424891668911438162528265022288591044583670496388826518875390625 : Rat) / (1 * 2 ^ 272))
def q11EdgeS005G034082P04AtanP5 : Rat := ((198600918554980253455335497034603350963569157162666423764117985452839407277876727391103515625 : Rat) / (1 * 2 ^ 340))
def q11EdgeS005G034082P04AtanP6 : Rat := ((572239066277596497811245492690007007188564092201638380141212881917391949443003210106360920153948120820556640625 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS005G034082P04AtanH6_exact : hsum (-q11EdgeS005G034082P04AtanDown ^ 2) 6 0 = q11EdgeS005G034082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1697454435 : Int) * (1697454435 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04AtanDown ^ 2) = (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) := pow_two q11EdgeS005G034082P04AtanDown
  have hBridge8 : (q11EdgeS005G034082P04AtanDown ^ 2) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P04AtanDown ^ 2)) = N3.frac (-2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082P04AtanH5_exact : hsum (-q11EdgeS005G034082P04AtanDown ^ 2) 5 1 = q11EdgeS005G034082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1697454435 : Int) * (1697454435 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04AtanDown ^ 2) = (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) := pow_two q11EdgeS005G034082P04AtanDown
  have hBridge8 : (q11EdgeS005G034082P04AtanDown ^ 2) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P04AtanDown ^ 2)) = N3.frac (-2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2881351558901169225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH6)) = q11EdgeS005G034082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P04AtanDown ^ 2) 5 0 q11EdgeS005G034082P04AtanH6 q11EdgeS005G034082P04AtanH5 q11EdgeS005G034082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9f589db4f5ab40ed : q11EdgeS005G034082P04AtanH4 = N3.frac (3220694792942770561391) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanH4_exact : hsum (-q11EdgeS005G034082P04AtanDown ^ 2) 4 2 = q11EdgeS005G034082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1697454435 : Int) * (1697454435 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04AtanDown ^ 2) = (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) := pow_two q11EdgeS005G034082P04AtanDown
  have hBridge8 : (q11EdgeS005G034082P04AtanDown ^ 2) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P04AtanDown ^ 2)) = N3.frac (-2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P04AtanH4 = N3.frac (3220694792942770561391) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_9f589db4f5ab40ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2881351558901169225 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-2881351558901169225 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH5) = N3.frac (-2881351558901169225) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-2881351558901169225 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3220694792942770561391 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH5)) = N3.frac (3220694792942770561391) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3220694792942770561391 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3220694792942770561391 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH5)) = q11EdgeS005G034082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P04AtanDown ^ 2) 4 1 q11EdgeS005G034082P04AtanH5 q11EdgeS005G034082P04AtanH4 q11EdgeS005G034082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fe830306b2c2b70d : q11EdgeS005G034082P04AtanH3 = N3.frac (951017403278614522807648688795261861599671) (((77 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanH3_exact : hsum (-q11EdgeS005G034082P04AtanDown ^ 2) 3 3 = q11EdgeS005G034082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1697454435 : Int) * (1697454435 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04AtanDown ^ 2) = (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) := pow_two q11EdgeS005G034082P04AtanDown
  have hBridge8 : (q11EdgeS005G034082P04AtanDown ^ 2) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P04AtanDown ^ 2)) = N3.frac (-2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P04AtanH3 = N3.frac (951017403278614522807648688795261861599671) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_fe830306b2c2b70d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P04AtanH4 = N3.frac (3220694792942770561391) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_9f589db4f5ab40ed
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2881351558901169225 : Int) * (3220694792942770561391 : Int) * (((11 * 2 ^ 136 : Nat) : Int) : Int) = (-1031105995821170043602029390371060265775 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH4) = N3.frac (-1031105995821170043602029390371060265775) (((11 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 136 : Nat) : Int) + (-1031105995821170043602029390371060265775 : Int) * 7) * (((77 * 2 ^ 136 : Nat) : Int) : Int) = (951017403278614522807648688795261861599671 : Int) * 7 * ((11 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH4)) = N3.frac (951017403278614522807648688795261861599671) (((77 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (951017403278614522807648688795261861599671 : Int) * ((77 * 2 ^ 136 : Nat) : Int) = (951017403278614522807648688795261861599671 : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH4)) = q11EdgeS005G034082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P04AtanDown ^ 2) 3 2 q11EdgeS005G034082P04AtanH4 q11EdgeS005G034082P04AtanH3 q11EdgeS005G034082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_99c27e29411ccb51 : q11EdgeS005G034082P04AtanH2 = N3.frac (1966046593139681130069460564802466333802893664722264519214670357) (((385 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanH2_exact : hsum (-q11EdgeS005G034082P04AtanDown ^ 2) 2 4 = q11EdgeS005G034082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1697454435 : Int) * (1697454435 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04AtanDown ^ 2) = (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) := pow_two q11EdgeS005G034082P04AtanDown
  have hBridge8 : (q11EdgeS005G034082P04AtanDown ^ 2) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P04AtanDown ^ 2)) = N3.frac (-2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P04AtanH2 = N3.frac (1966046593139681130069460564802466333802893664722264519214670357) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_99c27e29411ccb51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P04AtanH3 = N3.frac (951017403278614522807648688795261861599671) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_fe830306b2c2b70d
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2881351558901169225 : Int) * (951017403278614522807648688795261861599671 : Int) * (((77 * 2 ^ 204 : Nat) : Int) : Int) = (-2740215477478977879647346592369198500892084723627250775324975 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH3) = N3.frac (-2740215477478977879647346592369198500892084723627250775324975) (((77 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 204 : Nat) : Int) + (-2740215477478977879647346592369198500892084723627250775324975 : Int) * 5) * (((385 * 2 ^ 204 : Nat) : Int) : Int) = (1966046593139681130069460564802466333802893664722264519214670357 : Int) * 5 * ((77 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH3)) = N3.frac (1966046593139681130069460564802466333802893664722264519214670357) (((385 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (1966046593139681130069460564802466333802893664722264519214670357 : Int) * ((385 * 2 ^ 204 : Nat) : Int) = (1966046593139681130069460564802466333802893664722264519214670357 : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH3)) = q11EdgeS005G034082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P04AtanDown ^ 2) 2 3 q11EdgeS005G034082P04AtanH3 q11EdgeS005G034082P04AtanH2 q11EdgeS005G034082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_55a4e8a64247358c : q11EdgeS005G034082P04AtanH1 = N3.frac (580919454890160860300252951097354566354638462104724797478728210770805375554230220597) (((231 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanH1_exact : hsum (-q11EdgeS005G034082P04AtanDown ^ 2) 1 5 = q11EdgeS005G034082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1697454435 : Int) * (1697454435 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04AtanDown ^ 2) = (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) := pow_two q11EdgeS005G034082P04AtanDown
  have hBridge8 : (q11EdgeS005G034082P04AtanDown ^ 2) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P04AtanDown ^ 2)) = N3.frac (-2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P04AtanH1 = N3.frac (580919454890160860300252951097354566354638462104724797478728210770805375554230220597) (((231 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_55a4e8a64247358c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P04AtanH2 = N3.frac (1966046593139681130069460564802466333802893664722264519214670357) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_99c27e29411ccb51
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2881351558901169225 : Int) * (1966046593139681130069460564802466333802893664722264519214670357 : Int) * (((77 * 2 ^ 272 : Nat) : Int) : Int) = (-1132974283203070604080483521468993261299323317975514299264496865324809660049632665 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH2) = N3.frac (-1132974283203070604080483521468993261299323317975514299264496865324809660049632665) (((77 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 272 : Nat) : Int) + (-1132974283203070604080483521468993261299323317975514299264496865324809660049632665 : Int) * 3) * (((231 * 2 ^ 272 : Nat) : Int) : Int) = (580919454890160860300252951097354566354638462104724797478728210770805375554230220597 : Int) * 3 * ((77 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH2)) = N3.frac (580919454890160860300252951097354566354638462104724797478728210770805375554230220597) (((231 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (580919454890160860300252951097354566354638462104724797478728210770805375554230220597 : Int) * ((231 * 2 ^ 272 : Nat) : Int) = (580919454890160860300252951097354566354638462104724797478728210770805375554230220597 : Int) * ((231 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH2)) = q11EdgeS005G034082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P04AtanDown ^ 2) 1 4 q11EdgeS005G034082P04AtanH2 q11EdgeS005G034082P04AtanH1 q11EdgeS005G034082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_882a40b7c577586e : q11EdgeS005G034082P04AtanH0 = N3.frac (171902400755376330063373874633423351879137130677926616396490269202030240779054419563486937237416088738977) (((77 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanH0_exact : hsum (-q11EdgeS005G034082P04AtanDown ^ 2) 0 6 = q11EdgeS005G034082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1697454435 : Int) * (1697454435 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P04AtanDown ^ 2) = (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) := pow_two q11EdgeS005G034082P04AtanDown
  have hBridge8 : (q11EdgeS005G034082P04AtanDown ^ 2) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P04AtanDown ^ 2)) = N3.frac (-2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P04AtanH0 = N3.frac (171902400755376330063373874633423351879137130677926616396490269202030240779054419563486937237416088738977) (((77 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_882a40b7c577586e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P04AtanH1 = N3.frac (580919454890160860300252951097354566354638462104724797478728210770805375554230220597) (((231 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_55a4e8a64247358c
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2881351558901169225 : Int) * (580919454890160860300252951097354566354638462104724797478728210770805375554230220597 : Int) * (((77 * 2 ^ 340 : Nat) : Int) : Int) = (-557944392314594149549180970346857536229572609141397790808891572181733301817973230840629744497659175775 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((231 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH1) = N3.frac (-557944392314594149549180970346857536229572609141397790808891572181733301817973230840629744497659175775) (((77 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 340 : Nat) : Int) + (-557944392314594149549180970346857536229572609141397790808891572181733301817973230840629744497659175775 : Int) * 1) * (((77 * 2 ^ 340 : Nat) : Int) : Int) = (171902400755376330063373874633423351879137130677926616396490269202030240779054419563486937237416088738977 : Int) * 1 * ((77 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH1)) = N3.frac (171902400755376330063373874633423351879137130677926616396490269202030240779054419563486937237416088738977) (((77 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (171902400755376330063373874633423351879137130677926616396490269202030240779054419563486937237416088738977 : Int) * ((77 * 2 ^ 340 : Nat) : Int) = (171902400755376330063373874633423351879137130677926616396490269202030240779054419563486937237416088738977 : Int) * ((77 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P04AtanDown ^ 2)) * q11EdgeS005G034082P04AtanH1)) = q11EdgeS005G034082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P04AtanDown ^ 2) 0 5 q11EdgeS005G034082P04AtanH1 q11EdgeS005G034082P04AtanH0 q11EdgeS005G034082P04AtanH1_exact hBridge33
theorem q11EdgeS005G034082P04AtanP0_exact : (q11EdgeS005G034082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G034082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dfcda4d110f7f9d7 : q11EdgeS005G034082P04AtanP1 = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanP1_exact : (q11EdgeS005G034082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G034082P04AtanP1 = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_dfcda4d110f7f9d7
  have hBridge2 : q11EdgeS005G034082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1697454435 : Int) * (1697454435 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P04AtanDown ^ 2) = (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) := pow_two q11EdgeS005G034082P04AtanDown
  have hBridge10 : (q11EdgeS005G034082P04AtanDown ^ 2) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2881351558901169225 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P04AtanP0 * (q11EdgeS005G034082P04AtanDown ^ 2)) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2881351558901169225 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (2881351558901169225 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P04AtanP0 * (q11EdgeS005G034082P04AtanDown ^ 2)) = q11EdgeS005G034082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P04AtanDown ^ 2) 0 q11EdgeS005G034082P04AtanP0 q11EdgeS005G034082P04AtanP1 q11EdgeS005G034082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c7a67b5f1e65b095 : q11EdgeS005G034082P04AtanP2 = N3.frac (8302186805982198065762911072087100625) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanP2_exact : (q11EdgeS005G034082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G034082P04AtanP2 = N3.frac (8302186805982198065762911072087100625) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_c7a67b5f1e65b095
  have hBridge2 : q11EdgeS005G034082P04AtanP1 = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_dfcda4d110f7f9d7
  have hBridge3 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1697454435 : Int) * (1697454435 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P04AtanDown ^ 2) = (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) := pow_two q11EdgeS005G034082P04AtanDown
  have hBridge10 : (q11EdgeS005G034082P04AtanDown ^ 2) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2881351558901169225 : Int) * (2881351558901169225 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (8302186805982198065762911072087100625 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P04AtanP1 * (q11EdgeS005G034082P04AtanDown ^ 2)) = N3.frac (8302186805982198065762911072087100625) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8302186805982198065762911072087100625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (8302186805982198065762911072087100625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P04AtanP1 * (q11EdgeS005G034082P04AtanDown ^ 2)) = q11EdgeS005G034082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P04AtanDown ^ 2) 1 q11EdgeS005G034082P04AtanP1 q11EdgeS005G034082P04AtanP2 q11EdgeS005G034082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0b6c399b5b47d6fd : q11EdgeS005G034082P04AtanP3 = N3.frac (23921518895705525366802753070893679302123175352728265625) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanP3_exact : (q11EdgeS005G034082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G034082P04AtanP3 = N3.frac (23921518895705525366802753070893679302123175352728265625) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_0b6c399b5b47d6fd
  have hBridge2 : q11EdgeS005G034082P04AtanP2 = N3.frac (8302186805982198065762911072087100625) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_c7a67b5f1e65b095
  have hBridge3 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1697454435 : Int) * (1697454435 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P04AtanDown ^ 2) = (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) := pow_two q11EdgeS005G034082P04AtanDown
  have hBridge10 : (q11EdgeS005G034082P04AtanDown ^ 2) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8302186805982198065762911072087100625 : Int) * (2881351558901169225 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (23921518895705525366802753070893679302123175352728265625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P04AtanP2 * (q11EdgeS005G034082P04AtanDown ^ 2)) = N3.frac (23921518895705525366802753070893679302123175352728265625) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23921518895705525366802753070893679302123175352728265625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (23921518895705525366802753070893679302123175352728265625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P04AtanP2 * (q11EdgeS005G034082P04AtanDown ^ 2)) = q11EdgeS005G034082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P04AtanDown ^ 2) 2 q11EdgeS005G034082P04AtanP2 q11EdgeS005G034082P04AtanP3 q11EdgeS005G034082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c9dddd442d42986d : q11EdgeS005G034082P04AtanP4 = N3.frac (68926305761424891668911438162528265022288591044583670496388826518875390625) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanP4_exact : (q11EdgeS005G034082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G034082P04AtanP4 = N3.frac (68926305761424891668911438162528265022288591044583670496388826518875390625) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_c9dddd442d42986d
  have hBridge2 : q11EdgeS005G034082P04AtanP3 = N3.frac (23921518895705525366802753070893679302123175352728265625) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_0b6c399b5b47d6fd
  have hBridge3 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1697454435 : Int) * (1697454435 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P04AtanDown ^ 2) = (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) := pow_two q11EdgeS005G034082P04AtanDown
  have hBridge10 : (q11EdgeS005G034082P04AtanDown ^ 2) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23921518895705525366802753070893679302123175352728265625 : Int) * (2881351558901169225 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (68926305761424891668911438162528265022288591044583670496388826518875390625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P04AtanP3 * (q11EdgeS005G034082P04AtanDown ^ 2)) = N3.frac (68926305761424891668911438162528265022288591044583670496388826518875390625) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68926305761424891668911438162528265022288591044583670496388826518875390625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (68926305761424891668911438162528265022288591044583670496388826518875390625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P04AtanP3 * (q11EdgeS005G034082P04AtanDown ^ 2)) = q11EdgeS005G034082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P04AtanDown ^ 2) 3 q11EdgeS005G034082P04AtanP3 q11EdgeS005G034082P04AtanP4 q11EdgeS005G034082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a72de66838c25b48 : q11EdgeS005G034082P04AtanP5 = N3.frac (198600918554980253455335497034603350963569157162666423764117985452839407277876727391103515625) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanP5_exact : (q11EdgeS005G034082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G034082P04AtanP5 = N3.frac (198600918554980253455335497034603350963569157162666423764117985452839407277876727391103515625) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_a72de66838c25b48
  have hBridge2 : q11EdgeS005G034082P04AtanP4 = N3.frac (68926305761424891668911438162528265022288591044583670496388826518875390625) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_c9dddd442d42986d
  have hBridge3 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1697454435 : Int) * (1697454435 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P04AtanDown ^ 2) = (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) := pow_two q11EdgeS005G034082P04AtanDown
  have hBridge10 : (q11EdgeS005G034082P04AtanDown ^ 2) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68926305761424891668911438162528265022288591044583670496388826518875390625 : Int) * (2881351558901169225 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (198600918554980253455335497034603350963569157162666423764117985452839407277876727391103515625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P04AtanP4 * (q11EdgeS005G034082P04AtanDown ^ 2)) = N3.frac (198600918554980253455335497034603350963569157162666423764117985452839407277876727391103515625) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198600918554980253455335497034603350963569157162666423764117985452839407277876727391103515625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (198600918554980253455335497034603350963569157162666423764117985452839407277876727391103515625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P04AtanP4 * (q11EdgeS005G034082P04AtanDown ^ 2)) = q11EdgeS005G034082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P04AtanDown ^ 2) 4 q11EdgeS005G034082P04AtanP4 q11EdgeS005G034082P04AtanP5 q11EdgeS005G034082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b4ab7cb3076f9c1d : q11EdgeS005G034082P04AtanP6 = N3.frac (572239066277596497811245492690007007188564092201638380141212881917391949443003210106360920153948120820556640625) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanP6_exact : (q11EdgeS005G034082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G034082P04AtanP6 = N3.frac (572239066277596497811245492690007007188564092201638380141212881917391949443003210106360920153948120820556640625) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_b4ab7cb3076f9c1d
  have hBridge2 : q11EdgeS005G034082P04AtanP5 = N3.frac (198600918554980253455335497034603350963569157162666423764117985452839407277876727391103515625) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_a72de66838c25b48
  have hBridge3 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1697454435 : Int) * (1697454435 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2881351558901169225 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P04AtanDown ^ 2) = (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanDown) := pow_two q11EdgeS005G034082P04AtanDown
  have hBridge10 : (q11EdgeS005G034082P04AtanDown ^ 2) = N3.frac (2881351558901169225) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (198600918554980253455335497034603350963569157162666423764117985452839407277876727391103515625 : Int) * (2881351558901169225 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (572239066277596497811245492690007007188564092201638380141212881917391949443003210106360920153948120820556640625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P04AtanP5 * (q11EdgeS005G034082P04AtanDown ^ 2)) = N3.frac (572239066277596497811245492690007007188564092201638380141212881917391949443003210106360920153948120820556640625) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (572239066277596497811245492690007007188564092201638380141212881917391949443003210106360920153948120820556640625 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (572239066277596497811245492690007007188564092201638380141212881917391949443003210106360920153948120820556640625 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P04AtanP5 * (q11EdgeS005G034082P04AtanDown ^ 2)) = q11EdgeS005G034082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P04AtanDown ^ 2) 5 q11EdgeS005G034082P04AtanP5 q11EdgeS005G034082P04AtanP6 q11EdgeS005G034082P04AtanP5_exact hBridge19
def q11EdgeS005G034082P04AtanSeries : QI := ⟨((1119600605690069767143574120997510291450293744300165132808140240066244226673097056752965573995795176038739856400704275556103378312498985 : Rat) / (1001 * 2 ^ 442)), ((1119600605700558683515537810418410517448977627366059403772565221688944272067520040304826165662214275024779932296322434391837090818945239 : Rat) / (1001 * 2 ^ 442))⟩
def q11EdgeS005G034082P04AtanShifted : QI := ⟨((1861844045891794644799565365731293229020114934893282437939055047503075963346391093930029866274017716120465369942345091772616457230557045623906657886269 : Rat) / (477313995361328125 * 2 ^ 442)), ((1861844045896796149885844335145657175478778836428026182219238279541907775951106130725159625298502506815220680811923489223507625412664145099044072464323 : Rat) / (477313995361328125 * 2 ^ 442))⟩
def q11EdgeS005G034082P04AtanPositive : QI := ⟨((6653106482055246922765997346999424523127028366349373347957515594710573534717669799856773639814631137125608010810769882252807393818005311576290668568637 : Rat) / (477313995361328125 * 2 ^ 442)), ((6653106482060248427879380245747918700781375789352156416330861654019436523023025950520997499709364279858088071490018628509123255380701912764326551232451 : Rat) / (477313995361328125 * 2 ^ 442))⟩
def q11EdgeS005G034082P04AtanValue : QI := ⟨((-1349466316799 : Rat) / 1099511627776), ((-1349466316797 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_604aca2c614812bb : q11EdgeS005G034082P04AtanSeries.lo = N3.frac (1119600605690069767143574120997510291450293744300165132808140240066244226673097056752965573995795176038739856400704275556103378312498985) (((1001 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9597af664dd53570 : q11EdgeS005G034082P04AtanSeries.hi = N3.frac (1119600605700558683515537810418410517448977627366059403772565221688944272067520040304826165662214275024779932296322434391837090818945239) (((1001 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanSeries_exact : atser q11EdgeS005G034082P04AtanRatio = q11EdgeS005G034082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082P04AtanRatio q11EdgeS005G034082P04AtanDown q11EdgeS005G034082P04AtanUp q11EdgeS005G034082P04AtanH0 q11EdgeS005G034082P04AtanP6 q11EdgeS005G034082P04AtanSeries
    q11EdgeS005G034082P04AtanDown_exact q11EdgeS005G034082P04AtanUp_exact q11EdgeS005G034082P04AtanH0_exact q11EdgeS005G034082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P04AtanDown = N3.frac (1697454435) (17179869184) := by simp only [q11EdgeS005G034082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P04AtanUp = N3.frac (108637083841) (1099511627776) := by simp only [q11EdgeS005G034082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P04AtanH0 = N3.frac (171902400755376330063373874633423351879137130677926616396490269202030240779054419563486937237416088738977) (((77 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_882a40b7c577586e
  have hBridge7 : q11EdgeS005G034082P04AtanP6 = N3.frac (572239066277596497811245492690007007188564092201638380141212881917391949443003210106360920153948120820556640625) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_b4ab7cb3076f9c1d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 17179869184 ≤ (1697454435 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G034082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (1697454435 : Int) * (171902400755376330063373874633423351879137130677926616396490269202030240779054419563486937237416088738977 : Int) * (((77 * 2 ^ 374 : Nat) : Int) : Int) = (291796492549360901560097814559638467879806906442421091606766125891330143214523779594391665678218587770330066012995 : Int) * 17179869184 * ((77 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanH0) = N3.frac (291796492549360901560097814559638467879806906442421091606766125891330143214523779594391665678218587770330066012995) (((77 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1697454435 : Int) * (572239066277596497811245492690007007188564092201638380141212881917391949443003210106360920153948120820556640625 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (971349740933165116350166454440412474533304999589419982636917732689808268215321578714279165626000120446769708797607421875 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanP6) = N3.frac (971349740933165116350166454440412474533304999589419982636917732689808268215321578714279165626000120446769708797607421875) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (971349740933165116350166454440412474533304999589419982636917732689808268215321578714279165626000120446769708797607421875 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (971349740933165116350166454440412474533304999589419982636917732689808268215321578714279165626000120446769708797607421875 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanP6) / (13 : Rat)) = N3.frac (971349740933165116350166454440412474533304999589419982636917732689808268215321578714279165626000120446769708797607421875) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((291796492549360901560097814559638467879806906442421091606766125891330143214523779594391665678218587770330066012995 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (971349740933165116350166454440412474533304999589419982636917732689808268215321578714279165626000120446769708797607421875 : Int) * ((77 * 2 ^ 374 : Nat) : Int)) * (((1001 * 2 ^ 442 : Nat) : Int) : Int) = (1119600605690069767143574120997510291450293744300165132808140240066244226673097056752965573995795176038739856400704275556103378312498985 : Int) * ((77 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanH0) - ((q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanP6) / (13 : Rat))) = N3.frac (1119600605690069767143574120997510291450293744300165132808140240066244226673097056752965573995795176038739856400704275556103378312498985) (((1001 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((291796492549360901560097814559638467879806906442421091606766125891330143214523779594391665678218587770330066012995 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (971349740933165116350166454440412474533304999589419982636917732689808268215321578714279165626000120446769708797607421875 : Int) * ((77 * 2 ^ 374 : Nat) : Int)) * (((1001 * 2 ^ 442 : Nat) : Int) : Int) = (1119600605690219355003677828425428217084277567821243261778077010743570312003931287226270733518917175030246260419253078091258209855467735 : Int) * ((77 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanH0) + ((q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanP6) / (13 : Rat))) = N3.frac (1119600605690219355003677828425428217084277567821243261778077010743570312003931287226270733518917175030246260419253078091258209855467735) (((1001 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((108637083841 : Int) * 17179869184 - (1697454435 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082P04AtanUp - q11EdgeS005G034082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((1119600605690219355003677828425428217084277567821243261778077010743570312003931287226270733518917175030246260419253078091258209855467735 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 442 : Nat) : Int)) * (((1001 * 2 ^ 442 : Nat) : Int) : Int) = (1119600605700558683515537810418410517448977627366059403772565221688944272067520040304826165662214275024779932296322434391837090818945239 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanH0) + ((q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P04AtanUp - q11EdgeS005G034082P04AtanDown)) = N3.frac (1119600605700558683515537810418410517448977627366059403772565221688944272067520040304826165662214275024779932296322434391837090818945239) (((1001 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G034082P04AtanSeries.lo = N3.frac (1119600605690069767143574120997510291450293744300165132808140240066244226673097056752965573995795176038739856400704275556103378312498985) (((1001 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_604aca2c614812bb
  have hBridge52 : q11EdgeS005G034082P04AtanSeries.hi = N3.frac (1119600605700558683515537810418410517448977627366059403772565221688944272067520040304826165662214275024779932296322434391837090818945239) (((1001 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_9597af664dd53570
  have hInt53 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (1119600605690069767143574120997510291450293744300165132808140240066244226673097056752965573995795176038739856400704275556103378312498985 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) = (1119600605690069767143574120997510291450293744300165132808140240066244226673097056752965573995795176038739856400704275556103378312498985 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanH0) - ((q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanP6) / (13 : Rat))) = q11EdgeS005G034082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (1119600605700558683515537810418410517448977627366059403772565221688944272067520040304826165662214275024779932296322434391837090818945239 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) = (1119600605700558683515537810418410517448977627366059403772565221688944272067520040304826165662214275024779932296322434391837090818945239 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanH0) + ((q11EdgeS005G034082P04AtanDown * q11EdgeS005G034082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P04AtanUp - q11EdgeS005G034082P04AtanDown)) = q11EdgeS005G034082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2d30e8a67c94301b : q11EdgeS005G034082P04AtanShifted.lo = N3.frac (1861844045891794644799565365731293229020114934893282437939055047503075963346391093930029866274017716120465369942345091772616457230557045623906657886269) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcc60e2ba59b8642 : q11EdgeS005G034082P04AtanShifted.hi = N3.frac (1861844045896796149885844335145657175478778836428026182219238279541907775951106130725159625298502506815220680811923489223507625412664145099044072464323) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanShifted_exact : atanS q11EdgeS005G034082P04AtanReduced = q11EdgeS005G034082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082P04AtanReduced q11EdgeS005G034082P04AtanRatio q11EdgeS005G034082P04AtanIndex q11EdgeS005G034082P04AtanSeries q11EdgeS005G034082P04AtanShifted
    q11EdgeS005G034082P04AtanIndex_exact q11EdgeS005G034082P04AtanRatio_exact q11EdgeS005G034082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P04AtanSeries.lo = N3.frac (1119600605690069767143574120997510291450293744300165132808140240066244226673097056752965573995795176038739856400704275556103378312498985) (((1001 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_604aca2c614812bb
  have hBridge9 : q11EdgeS005G034082P04AtanSeries.hi = N3.frac (1119600605700558683515537810418410517448977627366059403772565221688944272067520040304826165662214275024779932296322434391837090818945239) (((1001 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_9597af664dd53570
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) + (1119600605690069767143574120997510291450293744300165132808140240066244226673097056752965573995795176038739856400704275556103378312498985 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (1861844045891794644799565365731293229020114934893282437939055047503075963346391093930029866274017716120465369942345091772616457230557045623906657886269 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G034082P04AtanSeries.lo) = N3.frac (1861844045891794644799565365731293229020114934893282437939055047503075963346391093930029866274017716120465369942345091772616457230557045623906657886269) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) + (1119600605700558683515537810418410517448977627366059403772565221688944272067520040304826165662214275024779932296322434391837090818945239 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (1861844045896796149885844335145657175478778836428026182219238279541907775951106130725159625298502506815220680811923489223507625412664145099044072464323 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G034082P04AtanSeries.hi) = N3.frac (1861844045896796149885844335145657175478778836428026182219238279541907775951106130725159625298502506815220680811923489223507625412664145099044072464323) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082P04AtanShifted.lo = N3.frac (1861844045891794644799565365731293229020114934893282437939055047503075963346391093930029866274017716120465369942345091772616457230557045623906657886269) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_2d30e8a67c94301b
  have hBridge21 : q11EdgeS005G034082P04AtanShifted.hi = N3.frac (1861844045896796149885844335145657175478778836428026182219238279541907775951106130725159625298502506815220680811923489223507625412664145099044072464323) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_bcc60e2ba59b8642
  have hInt22 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1861844045891794644799565365731293229020114934893282437939055047503075963346391093930029866274017716120465369942345091772616457230557045623906657886269 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (1861844045891794644799565365731293229020114934893282437939055047503075963346391093930029866274017716120465369942345091772616457230557045623906657886269 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G034082P04AtanSeries.lo) = q11EdgeS005G034082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1861844045896796149885844335145657175478778836428026182219238279541907775951106130725159625298502506815220680811923489223507625412664145099044072464323 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (1861844045896796149885844335145657175478778836428026182219238279541907775951106130725159625298502506815220680811923489223507625412664145099044072464323 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G034082P04AtanSeries.hi) = q11EdgeS005G034082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a4fb0bcc4a4918ff : q11EdgeS005G034082P04AtanPositive.lo = N3.frac (6653106482055246922765997346999424523127028366349373347957515594710573534717669799856773639814631137125608010810769882252807393818005311576290668568637) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_daf9205bdd414450 : q11EdgeS005G034082P04AtanPositive.hi = N3.frac (6653106482060248427879380245747918700781375789352156416330861654019436523023025950520997499709364279858088071490018628509123255380701912764326551232451) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G034082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P04AtanPositive_exact : atanP q11EdgeS005G034082P04AtanMagnitude = q11EdgeS005G034082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082P04AtanMagnitude q11EdgeS005G034082P04AtanReduced q11EdgeS005G034082P04AtanShifted q11EdgeS005G034082P04AtanPositive
    q11EdgeS005G034082P04AtanReduced_exact q11EdgeS005G034082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P04AtanMagnitude = N3.frac (235726726977371442509381) (84305063489450000000000) := by simp only [q11EdgeS005G034082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 84305063489450000000000 < (235726726977371442509381 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082P04AtanShifted.lo = N3.frac (1861844045891794644799565365731293229020114934893282437939055047503075963346391093930029866274017716120465369942345091772616457230557045623906657886269) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_2d30e8a67c94301b
  have hBridge24 : q11EdgeS005G034082P04AtanShifted.hi = N3.frac (1861844045896796149885844335145657175478778836428026182219238279541907775951106130725159625298502506815220680811923489223507625412664145099044072464323) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_bcc60e2ba59b8642
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) - (1861844045896796149885844335145657175478778836428026182219238279541907775951106130725159625298502506815220680811923489223507625412664145099044072464323 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (6653106482055246922765997346999424523127028366349373347957515594710573534717669799856773639814631137125608010810769882252807393818005311576290668568637 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P04AtanShifted.hi) = N3.frac (6653106482055246922765997346999424523127028366349373347957515594710573534717669799856773639814631137125608010810769882252807393818005311576290668568637) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) - (1861844045891794644799565365731293229020114934893282437939055047503075963346391093930029866274017716120465369942345091772616457230557045623906657886269 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (6653106482060248427879380245747918700781375789352156416330861654019436523023025950520997499709364279858088071490018628509123255380701912764326551232451 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P04AtanShifted.lo) = N3.frac (6653106482060248427879380245747918700781375789352156416330861654019436523023025950520997499709364279858088071490018628509123255380701912764326551232451) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082P04AtanPositive.lo = N3.frac (6653106482055246922765997346999424523127028366349373347957515594710573534717669799856773639814631137125608010810769882252807393818005311576290668568637) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_a4fb0bcc4a4918ff
  have hBridge46 : q11EdgeS005G034082P04AtanPositive.hi = N3.frac (6653106482060248427879380245747918700781375789352156416330861654019436523023025950520997499709364279858088071490018628509123255380701912764326551232451) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_daf9205bdd414450
  have hInt47 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (6653106482055246922765997346999424523127028366349373347957515594710573534717669799856773639814631137125608010810769882252807393818005311576290668568637 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (6653106482055246922765997346999424523127028366349373347957515594710573534717669799856773639814631137125608010810769882252807393818005311576290668568637 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P04AtanShifted.hi) = q11EdgeS005G034082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (6653106482060248427879380245747918700781375789352156416330861654019436523023025950520997499709364279858088071490018628509123255380701912764326551232451 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (6653106482060248427879380245747918700781375789352156416330861654019436523023025950520997499709364279858088071490018628509123255380701912764326551232451 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P04AtanShifted.lo) = q11EdgeS005G034082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082P04AtanValue_exact : atanI q11EdgeS005G034082P04AtanArgument = q11EdgeS005G034082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082P04AtanArgument q11EdgeS005G034082P04AtanMagnitude q11EdgeS005G034082P04AtanPositive q11EdgeS005G034082P04AtanValue
    q11EdgeS005G034082P04AtanMagnitude_exact q11EdgeS005G034082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P04AtanArgument = N3.frac (-235726726977371442509381) (84305063489450000000000) := by simp only [q11EdgeS005G034082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-235726726977371442509381 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G034082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P04AtanPositive.lo = N3.frac (6653106482055246922765997346999424523127028366349373347957515594710573534717669799856773639814631137125608010810769882252807393818005311576290668568637) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_a4fb0bcc4a4918ff
  have hBridge10 : q11EdgeS005G034082P04AtanPositive.hi = N3.frac (6653106482060248427879380245747918700781375789352156416330861654019436523023025950520997499709364279858088071490018628509123255380701912764326551232451) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_daf9205bdd414450
  have hBridge11 : (-q11EdgeS005G034082P04AtanPositive.hi) = N3.frac (-6653106482060248427879380245747918700781375789352156416330861654019436523023025950520997499709364279858088071490018628509123255380701912764326551232451) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (6653106482060248427879380245747918700781375789352156416330861654019436523023025950520997499709364279858088071490018628509123255380701912764326551232451) (((477313995361328125 * 2 ^ 442 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1349466316799 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) ≤ (-6653106482060248427879380245747918700781375789352156416330861654019436523023025950520997499709364279858088071490018628509123255380701912764326551232451 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4698447726871994758261422758538673678734983513849984579464123451171881763157288991255168706697671690447119205730305077747341455506561789991542035841024 rfl
  have hInt14 : (-6653106482060248427879380245747918700781375789352156416330861654019436523023025950520997499709364279858088071490018628509123255380701912764326551232451 : Int) * 1099511627776 < ((-1349466316799 : Int)+1) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 722338139954051480875281535069191139897581940156250560664099322646938410892381416289781255236398070637819470387595264832352161645438210008457964158975 rfl
  have hBridge15 : (rdn (-q11EdgeS005G034082P04AtanPositive.hi)) = N3.frac (-1349466316799) 1099511627776 := root129_rdn_cert (-1349466316799 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G034082P04AtanPositive.lo) = N3.frac (-6653106482055246922765997346999424523127028366349373347957515594710573534717669799856773639814631137125608010810769882252807393818005311576290668568637) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6653106482055246922765997346999424523127028366349373347957515594710573534717669799856773639814631137125608010810769882252807393818005311576290668568637) (((477313995361328125 * 2 ^ 442 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1349466316797 : Int)-1) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) < (-6653106482055246922765997346999424523127028366349373347957515594710573534717669799856773639814631137125608010810769882252807393818005311576290668568637 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4776874888591566964042944966520869408923255345233379601778882492734854545341898384226020519688897952266221750701443802776058890634590593978612148338687 rfl
  have hInt19 : (-6653106482055246922765997346999424523127028366349373347957515594710573534717669799856773639814631137125608010810769882252807393818005311576290668568637 : Int) * 1099511627776 ≤ (-1349466316797 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 643910978234479275093759327086995409709310108772855538349340281083965628707772023318929442245171808818716925416456539803634726517409406021387851661312 rfl
  have hBridge20 : (rup (-q11EdgeS005G034082P04AtanPositive.lo)) = N3.frac (-1349466316797) 1099511627776 := root129_rup_cert (-1349466316797 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082P04AtanValue.lo = N3.frac (-1349466316799) (1099511627776) := by simp only [q11EdgeS005G034082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G034082P04AtanValue.hi = N3.frac (-1349466316797) (1099511627776) := by simp only [q11EdgeS005G034082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1349466316799 : Int) * 1099511627776 = (-1349466316799 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G034082P04AtanPositive.hi)) = q11EdgeS005G034082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1349466316797 : Int) * 1099511627776 = (-1349466316797 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G034082P04AtanPositive.lo)) = q11EdgeS005G034082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G034082P04 : EV := ⟨⟨((618548339179 : Rat) / 1099511627776), ((309274169591 : Rat) / 549755813888)⟩, ⟨((-214989406739 : Rat) / 2199023255552), ((-13436837921 : Rat) / 137438953472)⟩, ⟨((-1349466316799 : Rat) / 1099511627776), ((-1349466316797 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G034082P04AtU_exact : edge q11EdgeS005G034082P04U q11EdgeS005G034082Y = q11EdgeS005G034082P04 := by
  refine q11Edge082_exact q11EdgeS005G034082P04U q11EdgeS005G034082Y q11EdgeS005G034082P04LogArgument q11EdgeS005G034082P04AtanArgument q11EdgeS005G034082P04LogValue q11EdgeS005G034082P04AtanValue q11EdgeS005G034082P04
    q11EdgeS005G034082P04LogArgument_exact q11EdgeS005G034082P04AtanArgument_exact q11EdgeS005G034082P04LogValue_exact q11EdgeS005G034082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P04U = N3.frac (-235726726977371442509381) (276060572069952724405000) := by simp only [q11EdgeS005G034082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-235726726977371442509381 : Int) * 1 < (0 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G034082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082P04LogValue.lo = N3.frac (-214989406739) (1099511627776) := by simp only [q11EdgeS005G034082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082P04LogValue.hi = N3.frac (-13436837921) (68719476736) := by simp only [q11EdgeS005G034082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-214989406739 : Int) * (2199023255552 : Int) = (-214989406739 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.lo) = N3.frac (-214989406739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-13436837921 : Int) * (137438953472 : Int) = (-13436837921 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.hi) = N3.frac (-13436837921) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082P04AtanValue.lo = N3.frac (-1349466316799) (1099511627776) := by simp only [q11EdgeS005G034082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082P04AtanValue.hi = N3.frac (-1349466316797) (1099511627776) := by simp only [q11EdgeS005G034082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-13436837921 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-150875791393 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.hi) - (1 : Rat)) = N3.frac (-150875791393) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (37941476120175935218738433884160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-235726726977371442509381 : Int) * (-150875791393 : Int) * (37941476120175935218738433884160000 : Int) = (35565456485192559191520860201557733 : Int) * 276060572069952724405000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.hi) - (1 : Rat))) = N3.frac (35565456485192559191520860201557733) (37941476120175935218738433884160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (-1349466316799 : Int) * (474268451502199190234230423552 : Int) = (-177760692991584284522297734375 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082P04AtanValue.lo) = N3.frac (-177760692991584284522297734375) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (37941476120175935218738433884160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (37941476120175935218738433884160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((35565456485192559191520860201557733 : Int) * 474268451502199190234230423552 + (-177760692991584284522297734375 : Int) * 37941476120175935218738433884160000) * (37941476120175935218738433884160000 : Int) = (21344601045865816429737041451557733 : Int) * 37941476120175935218738433884160000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P04AtanValue.lo)) = N3.frac (21344601045865816429737041451557733) (37941476120175935218738433884160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-214989406739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2414012662291 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.lo) - (1 : Rat)) = N3.frac (-2414012662291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-235726726977371442509381 : Int) * (-2414012662291 : Int) * (607063617922814963499814942146560000 : Int) = (569047303763788127245265877552451871 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.lo) - (1 : Rat))) = N3.frac (569047303763788127245265877552451871) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (-1349466316797 : Int) * (474268451502199190234230423552 : Int) = (-177760692991320831198893203125 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082P04AtanValue.hi) = N3.frac (-177760692991320831198893203125) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((569047303763788127245265877552451871 : Int) * 474268451502199190234230423552 + (-177760692991320831198893203125 : Int) * 607063617922814963499814942146560000) * (607063617922814963499814942146560000 : Int) = (341513616734897463310682577552451871 : Int) * 607063617922814963499814942146560000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P04AtanValue.hi)) = N3.frac (341513616734897463310682577552451871) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (37941476120175935218738433884160000 : Nat) := by decide +kernel
  have hInt79 : (618548339179 : Int) * 37941476120175935218738433884160000 ≤ (21344601045865816429737041451557733 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (21344601045865816429737041451557733 : Int) * 1099511627776 < ((618548339179 : Int)+1) * 37941476120175935218738433884160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P04AtanValue.lo))) = N3.frac (618548339179) 1099511627776 := root129_rdn_cert (618548339179 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt83 : ((618548339182 : Int)-1) * 607063617922814963499814942146560000 < (341513616734897463310682577552451871 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (341513616734897463310682577552451871 : Int) * 1099511627776 ≤ (618548339182 : Int) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P04AtanValue.hi))) = N3.frac (618548339182) 1099511627776 := root129_rup_cert (618548339182 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082P04.g.lo = N3.frac (618548339179) (1099511627776) := by simp only [q11EdgeS005G034082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (618548339179 : Int) * 1099511627776 = (618548339179 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P04AtanValue.lo))) = q11EdgeS005G034082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082P04.g.hi = N3.frac (309274169591) (549755813888) := by simp only [q11EdgeS005G034082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (618548339182 : Int) * 549755813888 = (309274169591 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P04AtanValue.hi))) = q11EdgeS005G034082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082P04.l.lo = N3.frac (-214989406739) (2199023255552) := by simp only [q11EdgeS005G034082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-214989406739 : Int) * 2199023255552 = (-214989406739 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.lo) = q11EdgeS005G034082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082P04.l.hi = N3.frac (-13436837921) (137438953472) := by simp only [q11EdgeS005G034082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-13436837921 : Int) * 137438953472 = (-13436837921 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P04LogValue.hi) = q11EdgeS005G034082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082P04.a.lo = N3.frac (-1349466316799) (1099511627776) := by simp only [q11EdgeS005G034082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1349466316799 : Int) * 1099511627776 = (-1349466316799 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082P04AtanValue.lo = q11EdgeS005G034082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082P04.a.hi = N3.frac (-1349466316797) (1099511627776) := by simp only [q11EdgeS005G034082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1349466316797 : Int) * 1099511627776 = (-1349466316797 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082P04AtanValue.hi = q11EdgeS005G034082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082P04_exact : edge (q11EdgeS005G034082X - pinnedEdge 4) q11EdgeS005G034082Y = q11EdgeS005G034082P04 := by
  rw [q11EdgeS005G034082P04U_exact]
  exact q11EdgeS005G034082P04AtU_exact

end Li2Lean.P0.Q11Data
end
