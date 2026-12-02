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

def q11EdgeS005G034082F04U : Rat := ((1213591276389880360616869 : Rat) / 276060572069952724405000)
def q11EdgeS005G034082F04LogArgument : Rat := ((1479911129859579180219000391764427815966207363161 : Rat) / 76209439451589562229298702971681882604025000000)
def q11EdgeS005G034082F04AtanArgument : Rat := ((1213591276389880360616869 : Rat) / 84305063489450000000000)
theorem q11EdgeS005G034082F04U_exact : q11EdgeS005G034082X + frequencyEdge 4 = q11EdgeS005G034082F04U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 2 + (9 : Int) * 276060572069952724405000) * (276060572069952724405000 : Int) = (1213591276389880360616869 : Int) * 276060572069952724405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X + frequencyEdge 4) = N3.frac (1213591276389880360616869) (276060572069952724405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082F04U = N3.frac (1213591276389880360616869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1213591276389880360616869 : Int) * 276060572069952724405000 = (1213591276389880360616869 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X + frequencyEdge 4) = q11EdgeS005G034082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082F04LogArgument_exact : q11EdgeS005G034082F04U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082F04LogArgument := by
  have hBridge1 : q11EdgeS005G034082F04U = N3.frac (1213591276389880360616869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1213591276389880360616869 : Int) * (1213591276389880360616869 : Int) * (76209439451589562229298702971681882604025000000 : Int) = (1472803786129618984808739089264427815966207363161 : Int) * 276060572069952724405000 * 276060572069952724405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F04U * q11EdgeS005G034082F04U) = N3.frac (1472803786129618984808739089264427815966207363161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04U ^ 2) = (q11EdgeS005G034082F04U * q11EdgeS005G034082F04U) := pow_two q11EdgeS005G034082F04U
  have hBridge8 : (q11EdgeS005G034082F04U ^ 2) = N3.frac (1472803786129618984808739089264427815966207363161) (76209439451589562229298702971681882604025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1472803786129618984808739089264427815966207363161 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 76209439451589562229298702971681882604025000000) * (76209439451589562229298702971681882604025000000 : Int) = (1479911129859579180219000391764427815966207363161 : Int) * 76209439451589562229298702971681882604025000000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082F04U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (1479911129859579180219000391764427815966207363161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082F04LogArgument = N3.frac (1479911129859579180219000391764427815966207363161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1479911129859579180219000391764427815966207363161 : Int) * 76209439451589562229298702971681882604025000000 = (1479911129859579180219000391764427815966207363161 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082F04U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082F04AtanArgument_exact : q11EdgeS005G034082F04U / q11EdgeS005G034082Y = q11EdgeS005G034082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G034082F04U = N3.frac (1213591276389880360616869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1213591276389880360616869 : Int) * 55212114413990544881 * (84305063489450000000000 : Int) = (1213591276389880360616869 : Int) * 276060572069952724405000 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F04U / q11EdgeS005G034082Y) = N3.frac (1213591276389880360616869) (84305063489450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082F04AtanArgument = N3.frac (1213591276389880360616869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1213591276389880360616869 : Int) * 84305063489450000000000 = (1213591276389880360616869 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082F04U / q11EdgeS005G034082Y) = q11EdgeS005G034082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082F04LogK : Int := 4
def q11EdgeS005G034082F04LogDown : Rat := ((1334463541413 : Rat) / 1099511627776)
def q11EdgeS005G034082F04LogUp : Rat := ((667231770707 : Rat) / 549755813888)
def q11EdgeS005G034082F04LogY : Rat := ((234951913637 : Rat) / 2433975169189)
theorem q11EdgeS005G034082F04LogK_exact : logRed q11EdgeS005G034082F04LogArgument = q11EdgeS005G034082F04LogK := by
  have hBridge1 : q11EdgeS005G034082F04LogArgument = N3.frac (1479911129859579180219000391764427815966207363161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (76209439451589562229298702971681882604025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (27205975284280785397162084982590654244186086441 : Int) * 1479911129859579180219000391764427815966207363161 + (-528312843023436998413952354546419853856513037705 : Int) * 76209439451589562229298702971681882604025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082F04LogArgument.num = (1479911129859579180219000391764427815966207363161 : Int) ∧ q11EdgeS005G034082F04LogArgument.den = (76209439451589562229298702971681882604025000000 : Nat) := N3.canonical hInt2 (27205975284280785397162084982590654244186086441) (-528312843023436998413952354546419853856513037705) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 160 ≤ 1479911129859579180219000391764427815966207363161 := by decide +kernel
  have hInt6 : (1479911129859579180219000391764427815966207363161 : Nat) < 2 ^ (160 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1479911129859579180219000391764427815966207363161 = 160 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 155 ≤ 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hInt9 : (76209439451589562229298702971681882604025000000 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 76209439451589562229298702971681882604025000000 = 155 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2438702062450865991337558495093820243328800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1479911129859579180219000391764427815966207363161 : Int) * 1 * (2438702062450865991337558495093820243328800000000 : Int) = (1479911129859579180219000391764427815966207363161 : Int) * 76209439451589562229298702971681882604025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082F04LogArgument / pow2z (5 : Int)) = N3.frac (1479911129859579180219000391764427815966207363161) (2438702062450865991337558495093820243328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2438702062450865991337558495093820243328800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1479911129859579180219000391764427815966207363161 : Int) * 3 ≤ (4 : Int) * 2438702062450865991337558495093820243328800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G034082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2438702062450865991337558495093820243328800000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (1479911129859579180219000391764427815966207363161 : Int) * 3 < (2 : Int) * 2438702062450865991337558495093820243328800000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G034082F04LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (160 : Int) - 155 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1479911129859579180219000391764427815966207363161 : Int) - (Nat.log2 76209439451589562229298702971681882604025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G034082F04LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS005G034082F04LogDown_exact : rdn (q11EdgeS005G034082F04LogArgument / pow2z q11EdgeS005G034082F04LogK) = q11EdgeS005G034082F04LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G034082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G034082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F04LogArgument = N3.frac (1479911129859579180219000391764427815966207363161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219351031225432995668779247546910121664400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1479911129859579180219000391764427815966207363161 : Int) * 1 * (1219351031225432995668779247546910121664400000000 : Int) = (1479911129859579180219000391764427815966207363161 : Int) * 76209439451589562229298702971681882604025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F04LogArgument / pow2z q11EdgeS005G034082F04LogK) = N3.frac (1479911129859579180219000391764427815966207363161) (1219351031225432995668779247546910121664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1219351031225432995668779247546910121664400000000 : Nat) := by decide +kernel
  have hInt17 : (1334463541413 : Int) * 1219351031225432995668779247546910121664400000000 ≤ (1479911129859579180219000391764427815966207363161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1479911129859579180219000391764427815966207363161 : Int) * 1099511627776 < ((1334463541413 : Int)+1) * 1219351031225432995668779247546910121664400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G034082F04LogArgument / pow2z q11EdgeS005G034082F04LogK)) = N3.frac (1334463541413) 1099511627776 := root129_rdn_cert (1334463541413 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082F04LogDown = N3.frac (1334463541413) (1099511627776) := by simp only [q11EdgeS005G034082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1334463541413 : Int) * 1099511627776 = (1334463541413 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G034082F04LogArgument / pow2z q11EdgeS005G034082F04LogK)) = q11EdgeS005G034082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082F04LogUp_exact : rup (q11EdgeS005G034082F04LogArgument / pow2z q11EdgeS005G034082F04LogK) = q11EdgeS005G034082F04LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G034082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G034082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F04LogArgument = N3.frac (1479911129859579180219000391764427815966207363161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219351031225432995668779247546910121664400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1479911129859579180219000391764427815966207363161 : Int) * 1 * (1219351031225432995668779247546910121664400000000 : Int) = (1479911129859579180219000391764427815966207363161 : Int) * 76209439451589562229298702971681882604025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F04LogArgument / pow2z q11EdgeS005G034082F04LogK) = N3.frac (1479911129859579180219000391764427815966207363161) (1219351031225432995668779247546910121664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1219351031225432995668779247546910121664400000000 : Nat) := by decide +kernel
  have hInt17 : ((1334463541414 : Int)-1) * 1219351031225432995668779247546910121664400000000 < (1479911129859579180219000391764427815966207363161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1479911129859579180219000391764427815966207363161 : Int) * 1099511627776 ≤ (1334463541414 : Int) * 1219351031225432995668779247546910121664400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G034082F04LogArgument / pow2z q11EdgeS005G034082F04LogK)) = N3.frac (1334463541414) 1099511627776 := root129_rup_cert (1334463541414 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082F04LogUp = N3.frac (667231770707) (549755813888) := by simp only [q11EdgeS005G034082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1334463541414 : Int) * 549755813888 = (667231770707 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G034082F04LogArgument / pow2z q11EdgeS005G034082F04LogK)) = q11EdgeS005G034082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082F04LogY_exact : logCoordinate q11EdgeS005G034082F04LogDown = q11EdgeS005G034082F04LogY := by
  have hBridge1 : q11EdgeS005G034082F04LogDown = N3.frac (1334463541413) (1099511627776) := by simp only [q11EdgeS005G034082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1334463541413 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (234951913637 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082F04LogDown - (1 : Rat)) = N3.frac (234951913637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1334463541413 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2433975169189 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082F04LogDown + (1 : Rat)) = N3.frac (2433975169189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (234951913637 : Int) * 1099511627776 * (2433975169189 : Int) = (234951913637 : Int) * 1099511627776 * (2433975169189 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082F04LogDown - (1 : Rat)) / (q11EdgeS005G034082F04LogDown + (1 : Rat))) = N3.frac (234951913637) (2433975169189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082F04LogDown = ((q11EdgeS005G034082F04LogDown - (1 : Rat)) / (q11EdgeS005G034082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082F04LogDown = N3.frac (234951913637) (2433975169189) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (234951913637 : Int) * 2433975169189 = (234951913637 : Int) * 2433975169189 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082F04LogDown = q11EdgeS005G034082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082F04LogH0 : Rat := ((3623439700720480736940638298496750030831151006399295862272355467510174655406599126233758101118810904145318964831987538359176084 : Rat) / 3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495)
def q11EdgeS005G034082F04LogH1 : Rat := ((204385737686217851459785407080170123253074620495500762419708892150294492448378005823674929177511919781 : Rat) / 609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095)
def q11EdgeS005G034082F04LogH2 : Rat := ((20722111500543077760840228608961500034854802943735847849378402837591280904864 : Rat) / 102920540677784204482131822425383050428135587458139382796546984414511366198695)
def q11EdgeS005G034082F04LogH3 : Rat := ((3499933063688132774257004213368920174877104596856575 : Rat) / 24321917332350865849633488309353298056911946044851813)
def q11EdgeS005G034082F04LogH4 : Rat := ((65663407982010027683204852 : Rat) / 586499277298633496316854379)
def q11EdgeS005G034082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082F04LogP1 : Rat := ((55202401721688306567769 : Rat) / 5924235124228621174917721)
def q11EdgeS005G034082F04LogP2 : Rat := ((3047305155842656113163847863392131940989637361 : Rat) / 35096561807144106565127688758085567181691119833841)
def q11EdgeS005G034082F04LogP3 : Rat := ((168218563381398293179290002335356371339530150218094471618145880817609 : Rat) / 207920284197543847438650146313905152380071893854827035952620170534366396361)
def q11EdgeS005G034082F04LogP4 : Rat := ((9286068712825234660782983232553562476841339378204905024043831418633919523510202786287044321 : Rat) / 1231768650682686395188617565392531259975396330607090364260209115137337208432263572169170411448813281)
def q11EdgeS005G034082F04LogP5 : Rat := ((512613295500579650694427237784724470671226994873251887845703868664931184598371477588701998208456092536819093089849 : Rat) / 7297287105298065717199244408916815878130173885820114480046850943203899399593967402248927259053006191204035816374228267052601)
def q11EdgeS005G034082F04LogP6 : Rat := ((28297485066101514764010389146316236476747066018277915746945290388152231354312434280205356542544560096046051960295294651455670270324476881 : Rat) / 43230844580787401762817193657322108836192985871198598211488389357232501835218451919475225171117521604284997010685936464742154242953848299841354042321)
theorem q11EdgeS005G034082F04LogH6_exact : hsum (q11EdgeS005G034082F04LogY ^ 2) 6 0 = q11EdgeS005G034082F04LogH6 := by
  have hBridge1 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge8 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082F04LogH5_exact : hsum (q11EdgeS005G034082F04LogY ^ 2) 5 1 = q11EdgeS005G034082F04LogH5 := by
  have hBridge1 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge8 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (55202401721688306567769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5924235124228621174917721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH6)) = q11EdgeS005G034082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F04LogY ^ 2) 5 0 q11EdgeS005G034082F04LogH6 q11EdgeS005G034082F04LogH5 q11EdgeS005G034082F04LogH6_exact hBridge32
theorem q11EdgeS005G034082F04LogH4_exact : hsum (q11EdgeS005G034082F04LogY ^ 2) 4 2 = q11EdgeS005G034082F04LogH4 := by
  have hBridge1 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge8 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F04LogH4 = N3.frac (65663407982010027683204852) (586499277298633496316854379) := by simp only [q11EdgeS005G034082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65166586366514832924094931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (55202401721688306567769 : Int) * (1 : Int) * (65166586366514832924094931 : Int) = (55202401721688306567769 : Int) * 5924235124228621174917721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH5) = N3.frac (55202401721688306567769) (65166586366514832924094931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65166586366514832924094931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (586499277298633496316854379 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65166586366514832924094931 + (55202401721688306567769 : Int) * 9) * (586499277298633496316854379 : Int) = (65663407982010027683204852 : Int) * 9 * 65166586366514832924094931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH5)) = N3.frac (65663407982010027683204852) (586499277298633496316854379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (586499277298633496316854379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (586499277298633496316854379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65663407982010027683204852 : Int) * 586499277298633496316854379 = (65663407982010027683204852 : Int) * 586499277298633496316854379 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH5)) = q11EdgeS005G034082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F04LogY ^ 2) 4 1 q11EdgeS005G034082F04LogH5 q11EdgeS005G034082F04LogH4 q11EdgeS005G034082F04LogH5_exact hBridge32
theorem q11EdgeS005G034082F04LogH3_exact : hsum (q11EdgeS005G034082F04LogY ^ 2) 3 3 = q11EdgeS005G034082F04LogH3 := by
  have hBridge1 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge8 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F04LogH3 = N3.frac (3499933063688132774257004213368920174877104596856575) (24321917332350865849633488309353298056911946044851813) := by simp only [q11EdgeS005G034082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F04LogH4 = N3.frac (65663407982010027683204852) (586499277298633496316854379) := by simp only [q11EdgeS005G034082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (586499277298633496316854379 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3474559618907266549947641187050471150987420863550259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (55202401721688306567769 : Int) * (65663407982010027683204852 : Int) * (3474559618907266549947641187050471150987420863550259 : Int) = (3624777825838032044194718045492717698526247615188 : Int) * 5924235124228621174917721 * 586499277298633496316854379 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH4) = N3.frac (3624777825838032044194718045492717698526247615188) (3474559618907266549947641187050471150987420863550259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3474559618907266549947641187050471150987420863550259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24321917332350865849633488309353298056911946044851813 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3474559618907266549947641187050471150987420863550259 + (3624777825838032044194718045492717698526247615188 : Int) * 7) * (24321917332350865849633488309353298056911946044851813 : Int) = (3499933063688132774257004213368920174877104596856575 : Int) * 7 * 3474559618907266549947641187050471150987420863550259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH4)) = N3.frac (3499933063688132774257004213368920174877104596856575) (24321917332350865849633488309353298056911946044851813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24321917332350865849633488309353298056911946044851813 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24321917332350865849633488309353298056911946044851813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3499933063688132774257004213368920174877104596856575 : Int) * 24321917332350865849633488309353298056911946044851813 = (3499933063688132774257004213368920174877104596856575 : Int) * 24321917332350865849633488309353298056911946044851813 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH4)) = q11EdgeS005G034082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F04LogY ^ 2) 3 2 q11EdgeS005G034082F04LogH4 q11EdgeS005G034082F04LogH3 q11EdgeS005G034082F04LogH4_exact hBridge32
theorem q11EdgeS005G034082F04LogH2_exact : hsum (q11EdgeS005G034082F04LogY ^ 2) 2 4 = q11EdgeS005G034082F04LogH2 := by
  have hBridge1 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge8 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F04LogH2 = N3.frac (20722111500543077760840228608961500034854802943735847849378402837591280904864) (102920540677784204482131822425383050428135587458139382796546984414511366198695) := by simp only [q11EdgeS005G034082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F04LogH3 = N3.frac (3499933063688132774257004213368920174877104596856575) (24321917332350865849633488309353298056911946044851813) := by simp only [q11EdgeS005G034082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24321917332350865849633488309353298056911946044851813 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20584108135556840896426364485076610085627117491627876559309396882902273239739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (55202401721688306567769 : Int) * (3499933063688132774257004213368920174877104596856575 : Int) * (20584108135556840896426364485076610085627117491627876559309396882902273239739 : Int) = (27600672997247372882772824776977989845537090421594258013801190937801533025 : Int) * 5924235124228621174917721 * 24321917332350865849633488309353298056911946044851813 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH3) = N3.frac (27600672997247372882772824776977989845537090421594258013801190937801533025) (20584108135556840896426364485076610085627117491627876559309396882902273239739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20584108135556840896426364485076610085627117491627876559309396882902273239739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (102920540677784204482131822425383050428135587458139382796546984414511366198695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20584108135556840896426364485076610085627117491627876559309396882902273239739 + (27600672997247372882772824776977989845537090421594258013801190937801533025 : Int) * 5) * (102920540677784204482131822425383050428135587458139382796546984414511366198695 : Int) = (20722111500543077760840228608961500034854802943735847849378402837591280904864 : Int) * 5 * 20584108135556840896426364485076610085627117491627876559309396882902273239739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH3)) = N3.frac (20722111500543077760840228608961500034854802943735847849378402837591280904864) (102920540677784204482131822425383050428135587458139382796546984414511366198695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102920540677784204482131822425383050428135587458139382796546984414511366198695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (102920540677784204482131822425383050428135587458139382796546984414511366198695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20722111500543077760840228608961500034854802943735847849378402837591280904864 : Int) * 102920540677784204482131822425383050428135587458139382796546984414511366198695 = (20722111500543077760840228608961500034854802943735847849378402837591280904864 : Int) * 102920540677784204482131822425383050428135587458139382796546984414511366198695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH3)) = q11EdgeS005G034082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F04LogY ^ 2) 2 3 q11EdgeS005G034082F04LogH3 q11EdgeS005G034082F04LogH2 q11EdgeS005G034082F04LogH3_exact hBridge32
theorem q11EdgeS005G034082F04LogH1_exact : hsum (q11EdgeS005G034082F04LogY ^ 2) 1 5 = q11EdgeS005G034082F04LogH1 := by
  have hBridge1 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge8 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F04LogH1 = N3.frac (204385737686217851459785407080170123253074620495500762419708892150294492448378005823674929177511919781) (609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095) := by simp only [q11EdgeS005G034082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F04LogH2 = N3.frac (20722111500543077760840228608961500034854802943735847849378402837591280904864) (102920540677784204482131822425383050428135587458139382796546984414511366198695) := by simp only [q11EdgeS005G034082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (102920540677784204482131822425383050428135587458139382796546984414511366198695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (55202401721688306567769 : Int) * (20722111500543077760840228608961500034854802943735847849378402837591280904864 : Int) * (609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095 : Int) = (1143910323574596253663508790402465357134225945330852316774388152633853057054516415761811288457728416 : Int) * 5924235124228621174917721 * 102920540677784204482131822425383050428135587458139382796546984414511366198695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH2) = N3.frac (1143910323574596253663508790402465357134225945330852316774388152633853057054516415761811288457728416) (609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095 + (1143910323574596253663508790402465357134225945330852316774388152633853057054516415761811288457728416 : Int) * 3) * (609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095 : Int) = (204385737686217851459785407080170123253074620495500762419708892150294492448378005823674929177511919781 : Int) * 3 * 609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH2)) = N3.frac (204385737686217851459785407080170123253074620495500762419708892150294492448378005823674929177511919781) (609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (204385737686217851459785407080170123253074620495500762419708892150294492448378005823674929177511919781 : Int) * 609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095 = (204385737686217851459785407080170123253074620495500762419708892150294492448378005823674929177511919781 : Int) * 609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH2)) = q11EdgeS005G034082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F04LogY ^ 2) 1 4 q11EdgeS005G034082F04LogH2 q11EdgeS005G034082F04LogH1 q11EdgeS005G034082F04LogH2_exact hBridge32
theorem q11EdgeS005G034082F04LogH0_exact : hsum (q11EdgeS005G034082F04LogY ^ 2) 0 6 = q11EdgeS005G034082F04LogH0 := by
  have hBridge1 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge8 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F04LogH0 = N3.frac (3623439700720480736940638298496750030831151006399295862272355467510174655406599126233758101118810904145318964831987538359176084) (3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495) := by simp only [q11EdgeS005G034082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F04LogH1 = N3.frac (204385737686217851459785407080170123253074620495500762419708892150294492448378005823674929177511919781) (609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095) := by simp only [q11EdgeS005G034082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (55202401721688306567769 : Int) * (204385737686217851459785407080170123253074620495500762419708892150294492448378005823674929177511919781 : Int) * (3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495 : Int) = (11282583597938206927012316082926171156714932918339194649164250624244452607585262120539107887572839499321235726744546168138589 : Int) * 5924235124228621174917721 * 609725482087929765618365694869302973687821183650509730308803511992981918173970468223739353667162574095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH1) = N3.frac (11282583597938206927012316082926171156714932918339194649164250624244452607585262120539107887572839499321235726744546168138589) (3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495 + (11282583597938206927012316082926171156714932918339194649164250624244452607585262120539107887572839499321235726744546168138589 : Int) * 1) * (3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495 : Int) = (3623439700720480736940638298496750030831151006399295862272355467510174655406599126233758101118810904145318964831987538359176084 : Int) * 1 * 3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH1)) = N3.frac (3623439700720480736940638298496750030831151006399295862272355467510174655406599126233758101118810904145318964831987538359176084) (3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3623439700720480736940638298496750030831151006399295862272355467510174655406599126233758101118810904145318964831987538359176084 : Int) * 3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495 = (3623439700720480736940638298496750030831151006399295862272355467510174655406599126233758101118810904145318964831987538359176084 : Int) * 3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082F04LogY ^ 2) * q11EdgeS005G034082F04LogH1)) = q11EdgeS005G034082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F04LogY ^ 2) 0 5 q11EdgeS005G034082F04LogH1 q11EdgeS005G034082F04LogH0 q11EdgeS005G034082F04LogH1_exact hBridge32
theorem q11EdgeS005G034082F04LogP0_exact : (q11EdgeS005G034082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082F04LogP0 := by
  have hBridge1 : q11EdgeS005G034082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082F04LogP1_exact : (q11EdgeS005G034082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082F04LogP1 := by
  have hBridge1 : q11EdgeS005G034082F04LogP1 = N3.frac (55202401721688306567769) (5924235124228621174917721) := by simp only [q11EdgeS005G034082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge10 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (55202401721688306567769 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 1 * 5924235124228621174917721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F04LogP0 * (q11EdgeS005G034082F04LogY ^ 2)) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55202401721688306567769 : Int) * 5924235124228621174917721 = (55202401721688306567769 : Int) * 5924235124228621174917721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F04LogP0 * (q11EdgeS005G034082F04LogY ^ 2)) = q11EdgeS005G034082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F04LogY ^ 2) 0 q11EdgeS005G034082F04LogP0 q11EdgeS005G034082F04LogP1 q11EdgeS005G034082F04LogP0_exact hBridge19
theorem q11EdgeS005G034082F04LogP2_exact : (q11EdgeS005G034082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082F04LogP2 := by
  have hBridge1 : q11EdgeS005G034082F04LogP2 = N3.frac (3047305155842656113163847863392131940989637361) (35096561807144106565127688758085567181691119833841) := by simp only [q11EdgeS005G034082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F04LogP1 = N3.frac (55202401721688306567769) (5924235124228621174917721) := by simp only [q11EdgeS005G034082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge10 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge9.trans hBridge8
  have hInt11 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35096561807144106565127688758085567181691119833841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (55202401721688306567769 : Int) * (55202401721688306567769 : Int) * (35096561807144106565127688758085567181691119833841 : Int) = (3047305155842656113163847863392131940989637361 : Int) * 5924235124228621174917721 * 5924235124228621174917721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F04LogP1 * (q11EdgeS005G034082F04LogY ^ 2)) = N3.frac (3047305155842656113163847863392131940989637361) (35096561807144106565127688758085567181691119833841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35096561807144106565127688758085567181691119833841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (35096561807144106565127688758085567181691119833841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3047305155842656113163847863392131940989637361 : Int) * 35096561807144106565127688758085567181691119833841 = (3047305155842656113163847863392131940989637361 : Int) * 35096561807144106565127688758085567181691119833841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F04LogP1 * (q11EdgeS005G034082F04LogY ^ 2)) = q11EdgeS005G034082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F04LogY ^ 2) 1 q11EdgeS005G034082F04LogP1 q11EdgeS005G034082F04LogP2 q11EdgeS005G034082F04LogP1_exact hBridge19
theorem q11EdgeS005G034082F04LogP3_exact : (q11EdgeS005G034082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082F04LogP3 := by
  have hBridge1 : q11EdgeS005G034082F04LogP3 = N3.frac (168218563381398293179290002335356371339530150218094471618145880817609) (207920284197543847438650146313905152380071893854827035952620170534366396361) := by simp only [q11EdgeS005G034082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F04LogP2 = N3.frac (3047305155842656113163847863392131940989637361) (35096561807144106565127688758085567181691119833841) := by simp only [q11EdgeS005G034082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge10 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge9.trans hBridge8
  have hInt11 : (35096561807144106565127688758085567181691119833841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (207920284197543847438650146313905152380071893854827035952620170534366396361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3047305155842656113163847863392131940989637361 : Int) * (55202401721688306567769 : Int) * (207920284197543847438650146313905152380071893854827035952620170534366396361 : Int) = (168218563381398293179290002335356371339530150218094471618145880817609 : Int) * 35096561807144106565127688758085567181691119833841 * 5924235124228621174917721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F04LogP2 * (q11EdgeS005G034082F04LogY ^ 2)) = N3.frac (168218563381398293179290002335356371339530150218094471618145880817609) (207920284197543847438650146313905152380071893854827035952620170534366396361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (207920284197543847438650146313905152380071893854827035952620170534366396361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (207920284197543847438650146313905152380071893854827035952620170534366396361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (168218563381398293179290002335356371339530150218094471618145880817609 : Int) * 207920284197543847438650146313905152380071893854827035952620170534366396361 = (168218563381398293179290002335356371339530150218094471618145880817609 : Int) * 207920284197543847438650146313905152380071893854827035952620170534366396361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F04LogP2 * (q11EdgeS005G034082F04LogY ^ 2)) = q11EdgeS005G034082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F04LogY ^ 2) 2 q11EdgeS005G034082F04LogP2 q11EdgeS005G034082F04LogP3 q11EdgeS005G034082F04LogP2_exact hBridge19
theorem q11EdgeS005G034082F04LogP4_exact : (q11EdgeS005G034082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082F04LogP4 := by
  have hBridge1 : q11EdgeS005G034082F04LogP4 = N3.frac (9286068712825234660782983232553562476841339378204905024043831418633919523510202786287044321) (1231768650682686395188617565392531259975396330607090364260209115137337208432263572169170411448813281) := by simp only [q11EdgeS005G034082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F04LogP3 = N3.frac (168218563381398293179290002335356371339530150218094471618145880817609) (207920284197543847438650146313905152380071893854827035952620170534366396361) := by simp only [q11EdgeS005G034082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge10 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge9.trans hBridge8
  have hInt11 : (207920284197543847438650146313905152380071893854827035952620170534366396361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1231768650682686395188617565392531259975396330607090364260209115137337208432263572169170411448813281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (168218563381398293179290002335356371339530150218094471618145880817609 : Int) * (55202401721688306567769 : Int) * (1231768650682686395188617565392531259975396330607090364260209115137337208432263572169170411448813281 : Int) = (9286068712825234660782983232553562476841339378204905024043831418633919523510202786287044321 : Int) * 207920284197543847438650146313905152380071893854827035952620170534366396361 * 5924235124228621174917721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F04LogP3 * (q11EdgeS005G034082F04LogY ^ 2)) = N3.frac (9286068712825234660782983232553562476841339378204905024043831418633919523510202786287044321) (1231768650682686395188617565392531259975396330607090364260209115137337208432263572169170411448813281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1231768650682686395188617565392531259975396330607090364260209115137337208432263572169170411448813281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1231768650682686395188617565392531259975396330607090364260209115137337208432263572169170411448813281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9286068712825234660782983232553562476841339378204905024043831418633919523510202786287044321 : Int) * 1231768650682686395188617565392531259975396330607090364260209115137337208432263572169170411448813281 = (9286068712825234660782983232553562476841339378204905024043831418633919523510202786287044321 : Int) * 1231768650682686395188617565392531259975396330607090364260209115137337208432263572169170411448813281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F04LogP3 * (q11EdgeS005G034082F04LogY ^ 2)) = q11EdgeS005G034082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F04LogY ^ 2) 3 q11EdgeS005G034082F04LogP3 q11EdgeS005G034082F04LogP4 q11EdgeS005G034082F04LogP3_exact hBridge19
theorem q11EdgeS005G034082F04LogP5_exact : (q11EdgeS005G034082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082F04LogP5 := by
  have hBridge1 : q11EdgeS005G034082F04LogP5 = N3.frac (512613295500579650694427237784724470671226994873251887845703868664931184598371477588701998208456092536819093089849) (7297287105298065717199244408916815878130173885820114480046850943203899399593967402248927259053006191204035816374228267052601) := by simp only [q11EdgeS005G034082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F04LogP4 = N3.frac (9286068712825234660782983232553562476841339378204905024043831418633919523510202786287044321) (1231768650682686395188617565392531259975396330607090364260209115137337208432263572169170411448813281) := by simp only [q11EdgeS005G034082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge10 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge9.trans hBridge8
  have hInt11 : (1231768650682686395188617565392531259975396330607090364260209115137337208432263572169170411448813281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7297287105298065717199244408916815878130173885820114480046850943203899399593967402248927259053006191204035816374228267052601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9286068712825234660782983232553562476841339378204905024043831418633919523510202786287044321 : Int) * (55202401721688306567769 : Int) * (7297287105298065717199244408916815878130173885820114480046850943203899399593967402248927259053006191204035816374228267052601 : Int) = (512613295500579650694427237784724470671226994873251887845703868664931184598371477588701998208456092536819093089849 : Int) * 1231768650682686395188617565392531259975396330607090364260209115137337208432263572169170411448813281 * 5924235124228621174917721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F04LogP4 * (q11EdgeS005G034082F04LogY ^ 2)) = N3.frac (512613295500579650694427237784724470671226994873251887845703868664931184598371477588701998208456092536819093089849) (7297287105298065717199244408916815878130173885820114480046850943203899399593967402248927259053006191204035816374228267052601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7297287105298065717199244408916815878130173885820114480046850943203899399593967402248927259053006191204035816374228267052601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7297287105298065717199244408916815878130173885820114480046850943203899399593967402248927259053006191204035816374228267052601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (512613295500579650694427237784724470671226994873251887845703868664931184598371477588701998208456092536819093089849 : Int) * 7297287105298065717199244408916815878130173885820114480046850943203899399593967402248927259053006191204035816374228267052601 = (512613295500579650694427237784724470671226994873251887845703868664931184598371477588701998208456092536819093089849 : Int) * 7297287105298065717199244408916815878130173885820114480046850943203899399593967402248927259053006191204035816374228267052601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F04LogP4 * (q11EdgeS005G034082F04LogY ^ 2)) = q11EdgeS005G034082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F04LogY ^ 2) 4 q11EdgeS005G034082F04LogP4 q11EdgeS005G034082F04LogP5 q11EdgeS005G034082F04LogP4_exact hBridge19
theorem q11EdgeS005G034082F04LogP6_exact : (q11EdgeS005G034082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082F04LogP6 := by
  have hBridge1 : q11EdgeS005G034082F04LogP6 = N3.frac (28297485066101514764010389146316236476747066018277915746945290388152231354312434280205356542544560096046051960295294651455670270324476881) (43230844580787401762817193657322108836192985871198598211488389357232501835218451919475225171117521604284997010685936464742154242953848299841354042321) := by simp only [q11EdgeS005G034082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F04LogP5 = N3.frac (512613295500579650694427237784724470671226994873251887845703868664931184598371477588701998208456092536819093089849) (7297287105298065717199244408916815878130173885820114480046850943203899399593967402248927259053006191204035816374228267052601) := by simp only [q11EdgeS005G034082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge10 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge9.trans hBridge8
  have hInt11 : (7297287105298065717199244408916815878130173885820114480046850943203899399593967402248927259053006191204035816374228267052601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (43230844580787401762817193657322108836192985871198598211488389357232501835218451919475225171117521604284997010685936464742154242953848299841354042321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (512613295500579650694427237784724470671226994873251887845703868664931184598371477588701998208456092536819093089849 : Int) * (55202401721688306567769 : Int) * (43230844580787401762817193657322108836192985871198598211488389357232501835218451919475225171117521604284997010685936464742154242953848299841354042321 : Int) = (28297485066101514764010389146316236476747066018277915746945290388152231354312434280205356542544560096046051960295294651455670270324476881 : Int) * 7297287105298065717199244408916815878130173885820114480046850943203899399593967402248927259053006191204035816374228267052601 * 5924235124228621174917721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F04LogP5 * (q11EdgeS005G034082F04LogY ^ 2)) = N3.frac (28297485066101514764010389146316236476747066018277915746945290388152231354312434280205356542544560096046051960295294651455670270324476881) (43230844580787401762817193657322108836192985871198598211488389357232501835218451919475225171117521604284997010685936464742154242953848299841354042321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43230844580787401762817193657322108836192985871198598211488389357232501835218451919475225171117521604284997010685936464742154242953848299841354042321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (43230844580787401762817193657322108836192985871198598211488389357232501835218451919475225171117521604284997010685936464742154242953848299841354042321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28297485066101514764010389146316236476747066018277915746945290388152231354312434280205356542544560096046051960295294651455670270324476881 : Int) * 43230844580787401762817193657322108836192985871198598211488389357232501835218451919475225171117521604284997010685936464742154242953848299841354042321 = (28297485066101514764010389146316236476747066018277915746945290388152231354312434280205356542544560096046051960295294651455670270324476881 : Int) * 43230844580787401762817193657322108836192985871198598211488389357232501835218451919475225171117521604284997010685936464742154242953848299841354042321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F04LogP5 * (q11EdgeS005G034082F04LogY ^ 2)) = q11EdgeS005G034082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F04LogY ^ 2) 5 q11EdgeS005G034082F04LogP5 q11EdgeS005G034082F04LogP6 q11EdgeS005G034082F04LogP5_exact hBridge19
def q11EdgeS005G034082F04LogPositive : QI := ⟨((3261428548667 : Rat) / 1099511627776), ((3261428548669 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082F04LogPositive_exact : logPos q11EdgeS005G034082F04LogArgument q11EdgeS005G034082F04LogK = q11EdgeS005G034082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082F04LogArgument q11EdgeS005G034082F04LogK q11EdgeS005G034082F04LogDown q11EdgeS005G034082F04LogUp q11EdgeS005G034082F04LogY q11EdgeS005G034082F04LogH0 q11EdgeS005G034082F04LogP6 q11EdgeS005G034082F04LogPositive
    q11EdgeS005G034082F04LogDown_exact q11EdgeS005G034082F04LogUp_exact q11EdgeS005G034082F04LogY_exact q11EdgeS005G034082F04LogH0_exact q11EdgeS005G034082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F04LogDown = N3.frac (1334463541413) (1099511627776) := by simp only [q11EdgeS005G034082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082F04LogUp = N3.frac (667231770707) (549755813888) := by simp only [q11EdgeS005G034082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082F04LogY = N3.frac (234951913637) (2433975169189) := by simp only [q11EdgeS005G034082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082F04LogH0 = N3.frac (3623439700720480736940638298496750030831151006399295862272355467510174655406599126233758101118810904145318964831987538359176084) (3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495) := by simp only [q11EdgeS005G034082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082F04LogP6 = N3.frac (28297485066101514764010389146316236476747066018277915746945290388152231354312434280205356542544560096046051960295294651455670270324476881) (43230844580787401762817193657322108836192985871198598211488389357232501835218451919475225171117521604284997010685936464742154242953848299841354042321) := by simp only [q11EdgeS005G034082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1334463541413 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2433975169189 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2433975169189 ≤ (234951913637 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G034082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (234951913637 : Int) * (3623439700720480736940638298496750030831151006399295862272355467510174655406599126233758101118810904145318964831987538359176084 : Int) * (8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555 : Int) = (851334091632555516782798965104063040169017678584832995770225908375015315055877513026753594448015972626884866723023376327625363974443857508 : Int) * 2433975169189 * 3612157117122542530013625982413823859674436073480956667623191216885930202799013864113218993231238064645997729105242992191037495 := by decide +kernel
  have hBridge21 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogH0) = N3.frac (851334091632555516782798965104063040169017678584832995770225908375015315055877513026753594448015972626884866723023376327625363974443857508) (8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (851334091632555516782798965104063040169017678584832995770225908375015315055877513026753594448015972626884866723023376327625363974443857508 : Int) * (8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555 : Int) = (1702668183265111033565597930208126080338035357169665991540451816750030630111755026053507188896031945253769733446046752655250727948887715016 : Int) * 1 * 8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogH0)) = N3.frac (1702668183265111033565597930208126080338035357169665991540451816750030630111755026053507188896031945253769733446046752655250727948887715016) (8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (43230844580787401762817193657322108836192985871198598211488389357232501835218451919475225171117521604284997010685936464742154242953848299841354042321 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (105222802252705379984492695781358757543243094672505694644027085289279085615185584509479372989964641122991938306458661447713689406753927126724999707017105041247669 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (234951913637 : Int) * (28297485066101514764010389146316236476747066018277915746945290388152231354312434280205356542544560096046051960295294651455670270324476881 : Int) * (105222802252705379984492695781358757543243094672505694644027085289279085615185584509479372989964641122991938306458661447713689406753927126724999707017105041247669 : Int) = (6648548267394980333108649386476054549375545813819570324040652213841029269167258606518047189008722399910368425350114621966280657687224936111915126197 : Int) * 2433975169189 * 43230844580787401762817193657322108836192985871198598211488389357232501835218451919475225171117521604284997010685936464742154242953848299841354042321 := by decide +kernel
  have hBridge31 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogP6) = N3.frac (6648548267394980333108649386476054549375545813819570324040652213841029269167258606518047189008722399910368425350114621966280657687224936111915126197) (105222802252705379984492695781358757543243094672505694644027085289279085615185584509479372989964641122991938306458661447713689406753927126724999707017105041247669) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2433975169189 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (234951913637 : Int) * (234951913637 : Int) * (5924235124228621174917721 : Int) = (55202401721688306567769 : Int) * 2433975169189 * 2433975169189 := by decide +kernel
  have hBridge36 : (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) = N3.frac (55202401721688306567769) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G034082F04LogY ^ 2) = (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogY) := pow_two q11EdgeS005G034082F04LogY
  have hBridge38 : (q11EdgeS005G034082F04LogY ^ 2) = N3.frac (55202401721688306567769) (5924235124228621174917721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5924235124228621174917721 - (55202401721688306567769 : Int) * 1) * (5924235124228621174917721 : Int) = (5869032722506932868349952 : Int) * 1 * 5924235124228621174917721 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G034082F04LogY ^ 2)) = N3.frac (5869032722506932868349952) (5924235124228621174917721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (105222802252705379984492695781358757543243094672505694644027085289279085615185584509479372989964641122991938306458661447713689406753927126724999707017105041247669 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5924235124228621174917721 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (104242329452684309307062940631268331742159759754141803585029434769731091315094802269741507658299240148384856621492624775328506301352194232358587814812187757641728 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5869032722506932868349952 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (6648548267394980333108649386476054549375545813819570324040652213841029269167258606518047189008722399910368425350114621966280657687224936111915126197 : Int) * 5924235124228621174917721 * (104242329452684309307062940631268331742159759754141803585029434769731091315094802269741507658299240148384856621492624775328506301352194232358587814812187757641728 : Int) = (6648548267394980333108649386476054549375545813819570324040652213841029269167258606518047189008722399910368425350114621966280657687224936111915126197 : Int) * 105222802252705379984492695781358757543243094672505694644027085289279085615185584509479372989964641122991938306458661447713689406753927126724999707017105041247669 * (5869032722506932868349952 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogP6) / ((1 : Rat) - (q11EdgeS005G034082F04LogY ^ 2))) = N3.frac (6648548267394980333108649386476054549375545813819570324040652213841029269167258606518047189008722399910368425350114621966280657687224936111915126197) (104242329452684309307062940631268331742159759754141803585029434769731091315094802269741507658299240148384856621492624775328506301352194232358587814812187757641728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (104242329452684309307062940631268331742159759754141803585029434769731091315094802269741507658299240148384856621492624775328506301352194232358587814812187757641728 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (52121164726342154653531470315634165871079879877070901792514717384865545657547401134870753829149620074192428310746312387664253150676097116179293907406093878820864 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (6648548267394980333108649386476054549375545813819570324040652213841029269167258606518047189008722399910368425350114621966280657687224936111915126197 : Int) * (52121164726342154653531470315634165871079879877070901792514717384865545657547401134870753829149620074192428310746312387664253150676097116179293907406093878820864 : Int) = (6648548267394980333108649386476054549375545813819570324040652213841029269167258606518047189008722399910368425350114621966280657687224936111915126197 : Int) * 1 * 104242329452684309307062940631268331742159759754141803585029434769731091315094802269741507658299240148384856621492624775328506301352194232358587814812187757641728 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogP6) / ((1 : Rat) - (q11EdgeS005G034082F04LogY ^ 2)))) = N3.frac (6648548267394980333108649386476054549375545813819570324040652213841029269167258606518047189008722399910368425350114621966280657687224936111915126197) (52121164726342154653531470315634165871079879877070901792514717384865545657547401134870753829149620074192428310746312387664253150676097116179293907406093878820864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G034082F04LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G034082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G034082F04LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G034082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((667231770707 : Int) * 1099511627776 - (1334463541413 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G034082F04LogUp - q11EdgeS005G034082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1334463541413 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1334463541413 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1334463541413 : Int) = (1 : Int) * 1099511627776 * (1334463541413 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G034082F04LogUp - q11EdgeS005G034082F04LogDown) / q11EdgeS005G034082F04LogDown) = N3.frac (1) (1334463541413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (52121164726342154653531470315634165871079879877070901792514717384865545657547401134870753829149620074192428310746312387664253150676097116179293907406093878820864 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1702668183265111033565597930208126080338035357169665991540451816750030630111755026053507188896031945253769733446046752655250727948887715016 : Int) * 52121164726342154653531470315634165871079879877070901792514717384865545657547401134870753829149620074192428310746312387664253150676097116179293907406093878820864 - (6648548267394980333108649386476054549375545813819570324040652213841029269167258606518047189008722399910368425350114621966280657687224936111915126197 : Int) * 8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555) * (8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560 : Int) = (1665502547191297643360966338668505272371089392683566338494614136259230191248155634394204413902030281922954783311301933037876253885853190840838685065907650593057367 : Int) * 8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555 * 52121164726342154653531470315634165871079879877070901792514717384865545657547401134870753829149620074192428310746312387664253150676097116179293907406093878820864 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogP6) / ((1 : Rat) - (q11EdgeS005G034082F04LogY ^ 2))))) = N3.frac (1665502547191297643360966338668505272371089392683566338494614136259230191248155634394204413902030281922954783311301933037876253885853190840838685065907650593057367) (8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G034082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (820159166321416427405614147384608971474473970386190299583905064440042022084743612981193006688088160728621546866716532131633927332072832505186414215279149056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1665502547191297643360966338668505272371089392683566338494614136259230191248155634394204413902030281922954783311301933037876253885853190840838685065907650593057367 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560) * (820159166321416427405614147384608971474473970386190299583905064440042022084743612981193006688088160728621546866716532131633927332072832505186414215279149056000000000000000000000 : Int) = (2432798755300893084773756416354768034347175609733990144468804607464187131820326268655297961076236772855941471231512728016351888744699818876527071233481469124673685976353086575783 : Int) * 8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogP6) / ((1 : Rat) - (q11EdgeS005G034082F04LogY ^ 2))))) + ((q11EdgeS005G034082F04LogK : Rat) * L2.lo)) = N3.frac (2432798755300893084773756416354768034347175609733990144468804607464187131820326268655297961076236772855941471231512728016351888744699818876527071233481469124673685976353086575783) (820159166321416427405614147384608971474473970386190299583905064440042022084743612981193006688088160728621546866716532131633927332072832505186414215279149056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (52121164726342154653531470315634165871079879877070901792514717384865545657547401134870753829149620074192428310746312387664253150676097116179293907406093878820864 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1702668183265111033565597930208126080338035357169665991540451816750030630111755026053507188896031945253769733446046752655250727948887715016 : Int) * 52121164726342154653531470315634165871079879877070901792514717384865545657547401134870753829149620074192428310746312387664253150676097116179293907406093878820864 + (6648548267394980333108649386476054549375545813819570324040652213841029269167258606518047189008722399910368425350114621966280657687224936111915126197 : Int) * 8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555) * (8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560 : Int) = (1665502547193491664289206682178431126668626490684860268613174594466163606478723174053029609242181237495327661703272354618241791711102063457875469294824582584702377 : Int) * 8791900730285590943335763411021053267463530536408976341247734480620030759071374851267328854501410914196679242090643601505137092702067741555 * 52121164726342154653531470315634165871079879877070901792514717384865545657547401134870753829149620074192428310746312387664253150676097116179293907406093878820864 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogP6) / ((1 : Rat) - (q11EdgeS005G034082F04LogY ^ 2))))) = N3.frac (1665502547193491664289206682178431126668626490684860268613174594466163606478723174053029609242181237495327661703272354618241791711102063457875469294824582584702377) (8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1334463541413 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1665502547193491664289206682178431126668626490684860268613174594466163606478723174053029609242181237495327661703272354618241791711102063457875469294824582584702377 : Int) * 1334463541413 + (1 : Int) * 8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560) * (8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560 : Int) = (1665502547199936195678007557671407919073538077629070155252376538473245719405162355350134780069436711258887888222710383325498347390855658370157393769970021336323497 : Int) * 8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560 * 1334463541413 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogP6) / ((1 : Rat) - (q11EdgeS005G034082F04LogY ^ 2))))) + ((q11EdgeS005G034082F04LogUp - q11EdgeS005G034082F04LogDown) / q11EdgeS005G034082F04LogDown)) = N3.frac (1665502547199936195678007557671407919073538077629070155252376538473245719405162355350134780069436711258887888222710383325498347390855658370157393769970021336323497) (8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G034082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (820159166321416427405614147384608971474473970386190299583905064440042022084743612981193006688088160728621546866716532131633927332072832505186414215279149056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1665502547199936195678007557671407919073538077629070155252376538473245719405162355350134780069436711258887888222710383325498347390855658370157393769970021336323497 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560) * (820159166321416427405614147384608971474473970386190299583905064440042022084743612981193006688088160728621546866716532131633927332072832505186414215279149056000000000000000000000 : Int) = (2432798755301716921324606444175573437939645726859865843152798435563712805051457482265941503013243505232511963254851732488759143554088459633627855133123325779789239258031097703257 : Int) * 8599992179846455517832692602079637368728180179716698795764928368502815033495321187253674381809687312241750671273141543964601769861556024169583494722005490005442560 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogP6) / ((1 : Rat) - (q11EdgeS005G034082F04LogY ^ 2))))) + ((q11EdgeS005G034082F04LogUp - q11EdgeS005G034082F04LogDown) / q11EdgeS005G034082F04LogDown)) + ((q11EdgeS005G034082F04LogK : Rat) * L2.hi)) = N3.frac (2432798755301716921324606444175573437939645726859865843152798435563712805051457482265941503013243505232511963254851732488759143554088459633627855133123325779789239258031097703257) (820159166321416427405614147384608971474473970386190299583905064440042022084743612981193006688088160728621546866716532131633927332072832505186414215279149056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (820159166321416427405614147384608971474473970386190299583905064440042022084743612981193006688088160728621546866716532131633927332072832505186414215279149056000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3261428548667 : Int) * 820159166321416427405614147384608971474473970386190299583905064440042022084743612981193006688088160728621546866716532131633927332072832505186414215279149056000000000000000000000 ≤ (2432798755300893084773756416354768034347175609733990144468804607464187131820326268655297961076236772855941471231512728016351888744699818876527071233481469124673685976353086575783 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (2432798755300893084773756416354768034347175609733990144468804607464187131820326268655297961076236772855941471231512728016351888744699818876527071233481469124673685976353086575783 : Int) * 1099511627776 < ((3261428548667 : Int)+1) * 820159166321416427405614147384608971474473970386190299583905064440042022084743612981193006688088160728621546866716532131633927332072832505186414215279149056000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogP6) / ((1 : Rat) - (q11EdgeS005G034082F04LogY ^ 2))))) + ((q11EdgeS005G034082F04LogK : Rat) * L2.lo))) = N3.frac (3261428548667) 1099511627776 := root129_rdn_cert (3261428548667 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (820159166321416427405614147384608971474473970386190299583905064440042022084743612981193006688088160728621546866716532131633927332072832505186414215279149056000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3261428548669 : Int)-1) * 820159166321416427405614147384608971474473970386190299583905064440042022084743612981193006688088160728621546866716532131633927332072832505186414215279149056000000000000000000000 < (2432798755301716921324606444175573437939645726859865843152798435563712805051457482265941503013243505232511963254851732488759143554088459633627855133123325779789239258031097703257 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (2432798755301716921324606444175573437939645726859865843152798435563712805051457482265941503013243505232511963254851732488759143554088459633627855133123325779789239258031097703257 : Int) * 1099511627776 ≤ (3261428548669 : Int) * 820159166321416427405614147384608971474473970386190299583905064440042022084743612981193006688088160728621546866716532131633927332072832505186414215279149056000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogP6) / ((1 : Rat) - (q11EdgeS005G034082F04LogY ^ 2))))) + ((q11EdgeS005G034082F04LogUp - q11EdgeS005G034082F04LogDown) / q11EdgeS005G034082F04LogDown)) + ((q11EdgeS005G034082F04LogK : Rat) * L2.hi))) = N3.frac (3261428548669) 1099511627776 := root129_rup_cert (3261428548669 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G034082F04LogPositive.lo = N3.frac (3261428548667) (1099511627776) := by simp only [q11EdgeS005G034082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G034082F04LogPositive.hi = N3.frac (3261428548669) (1099511627776) := by simp only [q11EdgeS005G034082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3261428548667 : Int) * 1099511627776 = (3261428548667 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogP6) / ((1 : Rat) - (q11EdgeS005G034082F04LogY ^ 2))))) + ((q11EdgeS005G034082F04LogK : Rat) * L2.lo))) = q11EdgeS005G034082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3261428548669 : Int) * 1099511627776 = (3261428548669 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F04LogY * q11EdgeS005G034082F04LogP6) / ((1 : Rat) - (q11EdgeS005G034082F04LogY ^ 2))))) + ((q11EdgeS005G034082F04LogUp - q11EdgeS005G034082F04LogDown) / q11EdgeS005G034082F04LogDown)) + ((q11EdgeS005G034082F04LogK : Rat) * L2.hi))) = q11EdgeS005G034082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G034082F04LogValue : QI := ⟨((3261428548667 : Rat) / 1099511627776), ((3261428548669 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082F04LogValue_exact : logI q11EdgeS005G034082F04LogArgument = q11EdgeS005G034082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082F04LogArgument q11EdgeS005G034082F04LogK q11EdgeS005G034082F04LogPositive q11EdgeS005G034082F04LogValue q11EdgeS005G034082F04LogK_exact q11EdgeS005G034082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F04LogArgument = N3.frac (1479911129859579180219000391764427815966207363161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 76209439451589562229298702971681882604025000000 < (1479911129859579180219000391764427815966207363161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082F04LogPositive.lo = N3.frac (3261428548667) (1099511627776) := by simp only [q11EdgeS005G034082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082F04LogPositive.hi = N3.frac (3261428548669) (1099511627776) := by simp only [q11EdgeS005G034082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082F04LogValue.lo = N3.frac (3261428548667) (1099511627776) := by simp only [q11EdgeS005G034082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082F04LogValue.hi = N3.frac (3261428548669) (1099511627776) := by simp only [q11EdgeS005G034082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3261428548667 : Int) * 1099511627776 = (3261428548667 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082F04LogPositive.lo = q11EdgeS005G034082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3261428548669 : Int) * 1099511627776 = (3261428548669 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082F04LogPositive.hi = q11EdgeS005G034082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082F04AtanMagnitude : Rat := ((1213591276389880360616869 : Rat) / 84305063489450000000000)
def q11EdgeS005G034082F04AtanReduced : Rat := ((84305063489450000000000 : Rat) / 1213591276389880360616869)
def q11EdgeS005G034082F04AtanRatio : Rat := ((84305063489450000000000 : Rat) / 1213591276389880360616869)
def q11EdgeS005G034082F04AtanDown : Rat := ((38190121909 : Rat) / 549755813888)
def q11EdgeS005G034082F04AtanUp : Rat := ((76380243819 : Rat) / 1099511627776)
def q11EdgeS005G034082F04AtanIndex : Nat := 0
theorem q11EdgeS005G034082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082F04AtanArgument = q11EdgeS005G034082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082F04AtanArgument = N3.frac (1213591276389880360616869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 84305063489450000000000 ≤ (1213591276389880360616869 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G034082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G034082F04AtanMagnitude = N3.frac (1213591276389880360616869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1213591276389880360616869 : Int) * 84305063489450000000000 = (1213591276389880360616869 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G034082F04AtanArgument = q11EdgeS005G034082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G034082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082F04AtanMagnitude = q11EdgeS005G034082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G034082F04AtanMagnitude = N3.frac (1213591276389880360616869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 84305063489450000000000 < (1213591276389880360616869 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1213591276389880360616869 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1213591276389880360616869 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 84305063489450000000000 * (1213591276389880360616869 : Int) = (84305063489450000000000 : Int) * 1 * (1213591276389880360616869 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082F04AtanMagnitude) = N3.frac (84305063489450000000000) (1213591276389880360616869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082F04AtanReduced = N3.frac (84305063489450000000000) (1213591276389880360616869) := by simp only [q11EdgeS005G034082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1213591276389880360616869 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1213591276389880360616869 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (84305063489450000000000 : Int) * 1213591276389880360616869 = (84305063489450000000000 : Int) * 1213591276389880360616869 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082F04AtanMagnitude) = q11EdgeS005G034082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082F04AtanIndex_exact : atIdx q11EdgeS005G034082F04AtanReduced = q11EdgeS005G034082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G034082F04AtanReduced = N3.frac (84305063489450000000000) (1213591276389880360616869) := by simp only [q11EdgeS005G034082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1213591276389880360616869 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (84305063489450000000000 : Int) * 8 < (1 : Int) * 1213591276389880360616869 := by decide +kernel
  have hBridge13 : q11EdgeS005G034082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G034082F04AtanIndex]
theorem q11EdgeS005G034082F04AtanRatio_exact : (q11EdgeS005G034082F04AtanReduced - (q11EdgeS005G034082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082F04AtanReduced * ((q11EdgeS005G034082F04AtanIndex : Rat) / 4)) = q11EdgeS005G034082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G034082F04AtanReduced = N3.frac (84305063489450000000000) (1213591276389880360616869) := by simp only [q11EdgeS005G034082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G034082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G034082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G034082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1213591276389880360616869 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1213591276389880360616869 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((84305063489450000000000 : Int) * 1 - (0 : Int) * 1213591276389880360616869) * (1213591276389880360616869 : Int) = (84305063489450000000000 : Int) * 1213591276389880360616869 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082F04AtanReduced - ((q11EdgeS005G034082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (84305063489450000000000) (1213591276389880360616869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1213591276389880360616869 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84305063489450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1213591276389880360616869 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082F04AtanReduced * ((q11EdgeS005G034082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082F04AtanReduced * ((q11EdgeS005G034082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1213591276389880360616869 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1213591276389880360616869 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (84305063489450000000000 : Int) * 1 * (1213591276389880360616869 : Int) = (84305063489450000000000 : Int) * 1213591276389880360616869 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082F04AtanReduced - ((q11EdgeS005G034082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082F04AtanReduced * ((q11EdgeS005G034082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (84305063489450000000000) (1213591276389880360616869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082F04AtanRatio = N3.frac (84305063489450000000000) (1213591276389880360616869) := by simp only [q11EdgeS005G034082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1213591276389880360616869 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1213591276389880360616869 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (84305063489450000000000 : Int) * 1213591276389880360616869 = (84305063489450000000000 : Int) * 1213591276389880360616869 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082F04AtanReduced - ((q11EdgeS005G034082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082F04AtanReduced * ((q11EdgeS005G034082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082F04AtanDown_exact : rdn q11EdgeS005G034082F04AtanRatio = q11EdgeS005G034082F04AtanDown := by
  have hBridge1 : q11EdgeS005G034082F04AtanRatio = N3.frac (84305063489450000000000) (1213591276389880360616869) := by simp only [q11EdgeS005G034082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1213591276389880360616869 : Nat) := by decide +kernel
  have hInt3 : (76380243818 : Int) * 1213591276389880360616869 ≤ (84305063489450000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (84305063489450000000000 : Int) * 1099511627776 < ((76380243818 : Int)+1) * 1213591276389880360616869 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082F04AtanRatio) = N3.frac (76380243818) 1099511627776 := root129_rdn_cert (76380243818 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (76380243818 : Int) * 549755813888 = (38190121909 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082F04AtanRatio) = q11EdgeS005G034082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082F04AtanUp_exact : rup q11EdgeS005G034082F04AtanRatio = q11EdgeS005G034082F04AtanUp := by
  have hBridge1 : q11EdgeS005G034082F04AtanRatio = N3.frac (84305063489450000000000) (1213591276389880360616869) := by simp only [q11EdgeS005G034082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1213591276389880360616869 : Nat) := by decide +kernel
  have hInt3 : ((76380243819 : Int)-1) * 1213591276389880360616869 < (84305063489450000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (84305063489450000000000 : Int) * 1099511627776 ≤ (76380243819 : Int) * 1213591276389880360616869 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082F04AtanRatio) = N3.frac (76380243819) 1099511627776 := root129_rup_cert (76380243819 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082F04AtanUp = N3.frac (76380243819) (1099511627776) := by simp only [q11EdgeS005G034082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (76380243819 : Int) * 1099511627776 = (76380243819 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082F04AtanRatio) = q11EdgeS005G034082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082F04AtanH0 : Rat := ((8723774066616135094436530077492923205968870038947672174107491489397248792922291254722414528168960212439617579889269806717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G034082F04AtanH1 : Rat := ((9609165361906812834815215178578857609439774055286991981395910392926536498913735037127386265088603 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G034082F04AtanH2 : Rat := ((19065941693119458188790955331463358914208425092811211073762575056870549517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G034082F04AtanH3 : Rat := ((9009233780381278035360533756313072792705554673679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G034082F04AtanH4 : Rat := ((3311419635237411694203455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G034082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082F04AtanP1 : Rat := ((1458485411424281804281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G034082F04AtanP2 : Rat := ((2127179695337456564573206738425940789926961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G034082F04AtanP3 : Rat := ((3102460553127628760443885423859715685747673746311056403287120041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G034082F04AtanP4 : Rat := ((4524893456255954529323040363007225868360079404363091045775786702650039521283714695521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G034082F04AtanP5 : Rat := ((6599491094198506322696592610261256703306277304533449517404318135406903625948288287509897516448684429325401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G034082F04AtanP6 : Rat := ((9625261483712992198427171695645348534310618342251733515559961851054824297399550248276179930073777765238206635447782963943841681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G034082F04AtanH6_exact : hsum (-q11EdgeS005G034082F04AtanDown ^ 2) 6 0 = q11EdgeS005G034082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38190121909 : Int) * (38190121909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04AtanDown ^ 2) = (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) := pow_two q11EdgeS005G034082F04AtanDown
  have hBridge8 : (q11EdgeS005G034082F04AtanDown ^ 2) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F04AtanDown ^ 2)) = N3.frac (-1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082F04AtanH5_exact : hsum (-q11EdgeS005G034082F04AtanDown ^ 2) 5 1 = q11EdgeS005G034082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38190121909 : Int) * (38190121909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04AtanDown ^ 2) = (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) := pow_two q11EdgeS005G034082F04AtanDown
  have hBridge8 : (q11EdgeS005G034082F04AtanDown ^ 2) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F04AtanDown ^ 2)) = N3.frac (-1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1458485411424281804281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH6)) = q11EdgeS005G034082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F04AtanDown ^ 2) 5 0 q11EdgeS005G034082F04AtanH6 q11EdgeS005G034082F04AtanH5 q11EdgeS005G034082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_32f60a5a92e18c7c : q11EdgeS005G034082F04AtanH4 = N3.frac (3311419635237411694203455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanH4_exact : hsum (-q11EdgeS005G034082F04AtanDown ^ 2) 4 2 = q11EdgeS005G034082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38190121909 : Int) * (38190121909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04AtanDown ^ 2) = (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) := pow_two q11EdgeS005G034082F04AtanDown
  have hBridge8 : (q11EdgeS005G034082F04AtanDown ^ 2) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F04AtanDown ^ 2)) = N3.frac (-1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F04AtanH4 = N3.frac (3311419635237411694203455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_32f60a5a92e18c7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1458485411424281804281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1458485411424281804281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH5) = N3.frac (-1458485411424281804281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1458485411424281804281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311419635237411694203455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH5)) = N3.frac (3311419635237411694203455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311419635237411694203455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311419635237411694203455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH5)) = q11EdgeS005G034082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F04AtanDown ^ 2) 4 1 q11EdgeS005G034082F04AtanH5 q11EdgeS005G034082F04AtanH4 q11EdgeS005G034082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8aa0f6d9472ef919 : q11EdgeS005G034082F04AtanH3 = N3.frac (9009233780381278035360533756313072792705554673679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanH3_exact : hsum (-q11EdgeS005G034082F04AtanDown ^ 2) 3 3 = q11EdgeS005G034082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38190121909 : Int) * (38190121909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04AtanDown ^ 2) = (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) := pow_two q11EdgeS005G034082F04AtanDown
  have hBridge8 : (q11EdgeS005G034082F04AtanDown ^ 2) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F04AtanDown ^ 2)) = N3.frac (-1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F04AtanH3 = N3.frac (9009233780381278035360533756313072792705554673679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8aa0f6d9472ef919
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F04AtanH4 = N3.frac (3311419635237411694203455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_32f60a5a92e18c7c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1458485411424281804281 : Int) * (3311419635237411694203455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4829657229097681574966592302704055916503990855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH4) = N3.frac (-4829657229097681574966592302704055916503990855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4829657229097681574966592302704055916503990855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9009233780381278035360533756313072792705554673679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH4)) = N3.frac (9009233780381278035360533756313072792705554673679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9009233780381278035360533756313072792705554673679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9009233780381278035360533756313072792705554673679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH4)) = q11EdgeS005G034082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F04AtanDown ^ 2) 3 2 q11EdgeS005G034082F04AtanH4 q11EdgeS005G034082F04AtanH3 q11EdgeS005G034082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ba17208af515256e : q11EdgeS005G034082F04AtanH2 = N3.frac (19065941693119458188790955331463358914208425092811211073762575056870549517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanH2_exact : hsum (-q11EdgeS005G034082F04AtanDown ^ 2) 2 4 = q11EdgeS005G034082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38190121909 : Int) * (38190121909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04AtanDown ^ 2) = (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) := pow_two q11EdgeS005G034082F04AtanDown
  have hBridge8 : (q11EdgeS005G034082F04AtanDown ^ 2) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F04AtanDown ^ 2)) = N3.frac (-1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F04AtanH2 = N3.frac (19065941693119458188790955331463358914208425092811211073762575056870549517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba17208af515256e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F04AtanH3 = N3.frac (9009233780381278035360533756313072792705554673679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8aa0f6d9472ef919
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1458485411424281804281 : Int) * (9009233780381278035360533756313072792705554673679 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-13139836036796925995637583753711127997209795609020091429588418300219799 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH3) = N3.frac (-13139836036796925995637583753711127997209795609020091429588418300219799) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-13139836036796925995637583753711127997209795609020091429588418300219799 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19065941693119458188790955331463358914208425092811211073762575056870549517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH3)) = N3.frac (19065941693119458188790955331463358914208425092811211073762575056870549517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19065941693119458188790955331463358914208425092811211073762575056870549517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19065941693119458188790955331463358914208425092811211073762575056870549517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH3)) = q11EdgeS005G034082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F04AtanDown ^ 2) 2 3 q11EdgeS005G034082F04AtanH3 q11EdgeS005G034082F04AtanH2 q11EdgeS005G034082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8d09d7b17fd551db : q11EdgeS005G034082F04AtanH1 = N3.frac (9609165361906812834815215178578857609439774055286991981395910392926536498913735037127386265088603) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanH1_exact : hsum (-q11EdgeS005G034082F04AtanDown ^ 2) 1 5 = q11EdgeS005G034082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38190121909 : Int) * (38190121909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04AtanDown ^ 2) = (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) := pow_two q11EdgeS005G034082F04AtanDown
  have hBridge8 : (q11EdgeS005G034082F04AtanDown ^ 2) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F04AtanDown ^ 2)) = N3.frac (-1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F04AtanH1 = N3.frac (9609165361906812834815215178578857609439774055286991981395910392926536498913735037127386265088603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8d09d7b17fd551db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F04AtanH2 = N3.frac (19065941693119458188790955331463358914208425092811211073762575056870549517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba17208af515256e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1458485411424281804281 : Int) * (19065941693119458188790955331463358914208425092811211073762575056870549517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-27807397814480700990449159803301345115396738939312508013593736115118904510639319421524713082277 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH2) = N3.frac (-27807397814480700990449159803301345115396738939312508013593736115118904510639319421524713082277) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-27807397814480700990449159803301345115396738939312508013593736115118904510639319421524713082277 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9609165361906812834815215178578857609439774055286991981395910392926536498913735037127386265088603 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH2)) = N3.frac (9609165361906812834815215178578857609439774055286991981395910392926536498913735037127386265088603) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9609165361906812834815215178578857609439774055286991981395910392926536498913735037127386265088603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9609165361906812834815215178578857609439774055286991981395910392926536498913735037127386265088603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH2)) = q11EdgeS005G034082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F04AtanDown ^ 2) 1 4 q11EdgeS005G034082F04AtanH2 q11EdgeS005G034082F04AtanH1 q11EdgeS005G034082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_09367310d9302fcc : q11EdgeS005G034082F04AtanH0 = N3.frac (8723774066616135094436530077492923205968870038947672174107491489397248792922291254722414528168960212439617579889269806717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanH0_exact : hsum (-q11EdgeS005G034082F04AtanDown ^ 2) 0 6 = q11EdgeS005G034082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38190121909 : Int) * (38190121909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F04AtanDown ^ 2) = (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) := pow_two q11EdgeS005G034082F04AtanDown
  have hBridge8 : (q11EdgeS005G034082F04AtanDown ^ 2) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F04AtanDown ^ 2)) = N3.frac (-1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F04AtanH0 = N3.frac (8723774066616135094436530077492923205968870038947672174107491489397248792922291254722414528168960212439617579889269806717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_09367310d9302fcc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F04AtanH1 = N3.frac (9609165361906812834815215178578857609439774055286991981395910392926536498913735037127386265088603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8d09d7b17fd551db
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1458485411424281804281 : Int) * (9609165361906812834815215178578857609439774055286991981395910392926536498913735037127386265088603 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-14014827496304615678469855114924591445612941670745278976722055928282467124930170464813156514318680065660243241169709443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH1) = N3.frac (-14014827496304615678469855114924591445612941670745278976722055928282467124930170464813156514318680065660243241169709443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-14014827496304615678469855114924591445612941670745278976722055928282467124930170464813156514318680065660243241169709443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8723774066616135094436530077492923205968870038947672174107491489397248792922291254722414528168960212439617579889269806717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH1)) = N3.frac (8723774066616135094436530077492923205968870038947672174107491489397248792922291254722414528168960212439617579889269806717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8723774066616135094436530077492923205968870038947672174107491489397248792922291254722414528168960212439617579889269806717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8723774066616135094436530077492923205968870038947672174107491489397248792922291254722414528168960212439617579889269806717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082F04AtanDown ^ 2)) * q11EdgeS005G034082F04AtanH1)) = q11EdgeS005G034082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F04AtanDown ^ 2) 0 5 q11EdgeS005G034082F04AtanH1 q11EdgeS005G034082F04AtanH0 q11EdgeS005G034082F04AtanH1_exact hBridge33
theorem q11EdgeS005G034082F04AtanP0_exact : (q11EdgeS005G034082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G034082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_09395656aa5a6868 : q11EdgeS005G034082F04AtanP1 = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanP1_exact : (q11EdgeS005G034082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G034082F04AtanP1 = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_09395656aa5a6868
  have hBridge2 : q11EdgeS005G034082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38190121909 : Int) * (38190121909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F04AtanDown ^ 2) = (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) := pow_two q11EdgeS005G034082F04AtanDown
  have hBridge10 : (q11EdgeS005G034082F04AtanDown ^ 2) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1458485411424281804281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F04AtanP0 * (q11EdgeS005G034082F04AtanDown ^ 2)) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1458485411424281804281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1458485411424281804281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F04AtanP0 * (q11EdgeS005G034082F04AtanDown ^ 2)) = q11EdgeS005G034082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F04AtanDown ^ 2) 0 q11EdgeS005G034082F04AtanP0 q11EdgeS005G034082F04AtanP1 q11EdgeS005G034082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b795375c21152ea2 : q11EdgeS005G034082F04AtanP2 = N3.frac (2127179695337456564573206738425940789926961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanP2_exact : (q11EdgeS005G034082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G034082F04AtanP2 = N3.frac (2127179695337456564573206738425940789926961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b795375c21152ea2
  have hBridge2 : q11EdgeS005G034082F04AtanP1 = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_09395656aa5a6868
  have hBridge3 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38190121909 : Int) * (38190121909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F04AtanDown ^ 2) = (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) := pow_two q11EdgeS005G034082F04AtanDown
  have hBridge10 : (q11EdgeS005G034082F04AtanDown ^ 2) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1458485411424281804281 : Int) * (1458485411424281804281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2127179695337456564573206738425940789926961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F04AtanP1 * (q11EdgeS005G034082F04AtanDown ^ 2)) = N3.frac (2127179695337456564573206738425940789926961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2127179695337456564573206738425940789926961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2127179695337456564573206738425940789926961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F04AtanP1 * (q11EdgeS005G034082F04AtanDown ^ 2)) = q11EdgeS005G034082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F04AtanDown ^ 2) 1 q11EdgeS005G034082F04AtanP1 q11EdgeS005G034082F04AtanP2 q11EdgeS005G034082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f83b104376989549 : q11EdgeS005G034082F04AtanP3 = N3.frac (3102460553127628760443885423859715685747673746311056403287120041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanP3_exact : (q11EdgeS005G034082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G034082F04AtanP3 = N3.frac (3102460553127628760443885423859715685747673746311056403287120041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f83b104376989549
  have hBridge2 : q11EdgeS005G034082F04AtanP2 = N3.frac (2127179695337456564573206738425940789926961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b795375c21152ea2
  have hBridge3 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38190121909 : Int) * (38190121909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F04AtanDown ^ 2) = (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) := pow_two q11EdgeS005G034082F04AtanDown
  have hBridge10 : (q11EdgeS005G034082F04AtanDown ^ 2) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2127179695337456564573206738425940789926961 : Int) * (1458485411424281804281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3102460553127628760443885423859715685747673746311056403287120041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F04AtanP2 * (q11EdgeS005G034082F04AtanDown ^ 2)) = N3.frac (3102460553127628760443885423859715685747673746311056403287120041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3102460553127628760443885423859715685747673746311056403287120041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3102460553127628760443885423859715685747673746311056403287120041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F04AtanP2 * (q11EdgeS005G034082F04AtanDown ^ 2)) = q11EdgeS005G034082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F04AtanDown ^ 2) 2 q11EdgeS005G034082F04AtanP2 q11EdgeS005G034082F04AtanP3 q11EdgeS005G034082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c3c4a9f69680bc1b : q11EdgeS005G034082F04AtanP4 = N3.frac (4524893456255954529323040363007225868360079404363091045775786702650039521283714695521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanP4_exact : (q11EdgeS005G034082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G034082F04AtanP4 = N3.frac (4524893456255954529323040363007225868360079404363091045775786702650039521283714695521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c3c4a9f69680bc1b
  have hBridge2 : q11EdgeS005G034082F04AtanP3 = N3.frac (3102460553127628760443885423859715685747673746311056403287120041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f83b104376989549
  have hBridge3 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38190121909 : Int) * (38190121909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F04AtanDown ^ 2) = (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) := pow_two q11EdgeS005G034082F04AtanDown
  have hBridge10 : (q11EdgeS005G034082F04AtanDown ^ 2) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3102460553127628760443885423859715685747673746311056403287120041 : Int) * (1458485411424281804281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4524893456255954529323040363007225868360079404363091045775786702650039521283714695521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F04AtanP3 * (q11EdgeS005G034082F04AtanDown ^ 2)) = N3.frac (4524893456255954529323040363007225868360079404363091045775786702650039521283714695521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4524893456255954529323040363007225868360079404363091045775786702650039521283714695521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4524893456255954529323040363007225868360079404363091045775786702650039521283714695521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F04AtanP3 * (q11EdgeS005G034082F04AtanDown ^ 2)) = q11EdgeS005G034082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F04AtanDown ^ 2) 3 q11EdgeS005G034082F04AtanP3 q11EdgeS005G034082F04AtanP4 q11EdgeS005G034082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1bee9d215934b344 : q11EdgeS005G034082F04AtanP5 = N3.frac (6599491094198506322696592610261256703306277304533449517404318135406903625948288287509897516448684429325401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanP5_exact : (q11EdgeS005G034082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G034082F04AtanP5 = N3.frac (6599491094198506322696592610261256703306277304533449517404318135406903625948288287509897516448684429325401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1bee9d215934b344
  have hBridge2 : q11EdgeS005G034082F04AtanP4 = N3.frac (4524893456255954529323040363007225868360079404363091045775786702650039521283714695521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c3c4a9f69680bc1b
  have hBridge3 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38190121909 : Int) * (38190121909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F04AtanDown ^ 2) = (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) := pow_two q11EdgeS005G034082F04AtanDown
  have hBridge10 : (q11EdgeS005G034082F04AtanDown ^ 2) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4524893456255954529323040363007225868360079404363091045775786702650039521283714695521 : Int) * (1458485411424281804281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6599491094198506322696592610261256703306277304533449517404318135406903625948288287509897516448684429325401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F04AtanP4 * (q11EdgeS005G034082F04AtanDown ^ 2)) = N3.frac (6599491094198506322696592610261256703306277304533449517404318135406903625948288287509897516448684429325401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6599491094198506322696592610261256703306277304533449517404318135406903625948288287509897516448684429325401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6599491094198506322696592610261256703306277304533449517404318135406903625948288287509897516448684429325401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F04AtanP4 * (q11EdgeS005G034082F04AtanDown ^ 2)) = q11EdgeS005G034082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F04AtanDown ^ 2) 4 q11EdgeS005G034082F04AtanP4 q11EdgeS005G034082F04AtanP5 q11EdgeS005G034082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2a94ef27d79bb858 : q11EdgeS005G034082F04AtanP6 = N3.frac (9625261483712992198427171695645348534310618342251733515559961851054824297399550248276179930073777765238206635447782963943841681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanP6_exact : (q11EdgeS005G034082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G034082F04AtanP6 = N3.frac (9625261483712992198427171695645348534310618342251733515559961851054824297399550248276179930073777765238206635447782963943841681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a94ef27d79bb858
  have hBridge2 : q11EdgeS005G034082F04AtanP5 = N3.frac (6599491094198506322696592610261256703306277304533449517404318135406903625948288287509897516448684429325401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1bee9d215934b344
  have hBridge3 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38190121909 : Int) * (38190121909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1458485411424281804281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F04AtanDown ^ 2) = (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanDown) := pow_two q11EdgeS005G034082F04AtanDown
  have hBridge10 : (q11EdgeS005G034082F04AtanDown ^ 2) = N3.frac (1458485411424281804281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6599491094198506322696592610261256703306277304533449517404318135406903625948288287509897516448684429325401 : Int) * (1458485411424281804281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9625261483712992198427171695645348534310618342251733515559961851054824297399550248276179930073777765238206635447782963943841681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F04AtanP5 * (q11EdgeS005G034082F04AtanDown ^ 2)) = N3.frac (9625261483712992198427171695645348534310618342251733515559961851054824297399550248276179930073777765238206635447782963943841681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9625261483712992198427171695645348534310618342251733515559961851054824297399550248276179930073777765238206635447782963943841681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9625261483712992198427171695645348534310618342251733515559961851054824297399550248276179930073777765238206635447782963943841681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F04AtanP5 * (q11EdgeS005G034082F04AtanDown ^ 2)) = q11EdgeS005G034082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F04AtanDown ^ 2) 5 q11EdgeS005G034082F04AtanP5 q11EdgeS005G034082F04AtanP6 q11EdgeS005G034082F04AtanP5_exact hBridge19
def q11EdgeS005G034082F04AtanSeries : QI := ⟨((1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731 : Rat) / (45045 * 2 ^ 507)), ((1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G034082F04AtanShifted : QI := ⟨((1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731 : Rat) / (45045 * 2 ^ 507)), ((1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G034082F04AtanPositive : QI := ⟨((540496081617367506538951395752494626233794911271032393842052082742013851061858885360324816116807412427096056103264778612162299685955505797688115301265207444050992913382471 : Rat) / (859165191650390625 * 2 ^ 507)), ((540496081617694959631872587581461686282540555140871370378490817217735688599724342139349415061695737922645865904704826086004486980408505500140111668067521697843866247431097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G034082F04AtanValue : QI := ⟨((1650851091149 : Rat) / 1099511627776), ((1650851091151 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9d13f4d92eb27af0 : q11EdgeS005G034082F04AtanSeries.lo = N3.frac (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eed78439c8a31e95 : q11EdgeS005G034082F04AtanSeries.hi = N3.frac (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanSeries_exact : atser q11EdgeS005G034082F04AtanRatio = q11EdgeS005G034082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082F04AtanRatio q11EdgeS005G034082F04AtanDown q11EdgeS005G034082F04AtanUp q11EdgeS005G034082F04AtanH0 q11EdgeS005G034082F04AtanP6 q11EdgeS005G034082F04AtanSeries
    q11EdgeS005G034082F04AtanDown_exact q11EdgeS005G034082F04AtanUp_exact q11EdgeS005G034082F04AtanH0_exact q11EdgeS005G034082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F04AtanDown = N3.frac (38190121909) (549755813888) := by simp only [q11EdgeS005G034082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082F04AtanUp = N3.frac (76380243819) (1099511627776) := by simp only [q11EdgeS005G034082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082F04AtanH0 = N3.frac (8723774066616135094436530077492923205968870038947672174107491489397248792922291254722414528168960212439617579889269806717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_09367310d9302fcc
  have hBridge7 : q11EdgeS005G034082F04AtanP6 = N3.frac (9625261483712992198427171695645348534310618342251733515559961851054824297399550248276179930073777765238206635447782963943841681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a94ef27d79bb858
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (38190121909 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G034082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38190121909 : Int) * (8723774066616135094436530077492923205968870038947672174107491489397248792922291254722414528168960212439617579889269806717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (333161995110642886362944311322399954320726263246389178400932173250260912330905399381453582785605305062839533677310760639515097062753 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanH0) = N3.frac (333161995110642886362944311322399954320726263246389178400932173250260912330905399381453582785605305062839533677310760639515097062753) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38190121909 : Int) * (9625261483712992198427171695645348534310618342251733515559961851054824297399550248276179930073777765238206635447782963943841681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (367589909469001390025099605114770104954116983763765188525816091491173040160264095663438528630336668218620693832283552196788665227185489029 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanP6) = N3.frac (367589909469001390025099605114770104954116983763765188525816091491173040160264095663438528630336668218620693832283552196788665227185489029) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (367589909469001390025099605114770104954116983763765188525816091491173040160264095663438528630336668218620693832283552196788665227185489029 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (367589909469001390025099605114770104954116983763765188525816091491173040160264095663438528630336668218620693832283552196788665227185489029 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanP6) / (13 : Rat)) = N3.frac (367589909469001390025099605114770104954116983763765188525816091491173040160264095663438528630336668218620693832283552196788665227185489029) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((333161995110642886362944311322399954320726263246389178400932173250260912330905399381453582785605305062839533677310760639515097062753 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (367589909469001390025099605114770104954116983763765188525816091491173040160264095663438528630336668218620693832283552196788665227185489029 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanH0) - ((q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanP6) / (13 : Rat))) = N3.frac (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((333161995110642886362944311322399954320726263246389178400932173250260912330905399381453582785605305062839533677310760639515097062753 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (367589909469001390025099605114770104954116983763765188525816091491173040160264095663438528630336668218620693832283552196788665227185489029 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1308996448511633118310318867213320735782111432951879913266662633505451877007760470205231133289196334940952988003419355754261088554408956475907488350797638701 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanH0) + ((q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanP6) / (13 : Rat))) = N3.frac (1308996448511633118310318867213320735782111432951879913266662633505451877007760470205231133289196334940952988003419355754261088554408956475907488350797638701) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((76380243819 : Int) * 549755813888 - (38190121909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082F04AtanUp - q11EdgeS005G034082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1308996448511633118310318867213320735782111432951879913266662633505451877007760470205231133289196334940952988003419355754261088554408956475907488350797638701 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanH0) + ((q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G034082F04AtanUp - q11EdgeS005G034082F04AtanDown)) = N3.frac (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G034082F04AtanSeries.lo = N3.frac (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d13f4d92eb27af0
  have hBridge52 : q11EdgeS005G034082F04AtanSeries.hi = N3.frac (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eed78439c8a31e95
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanH0) - ((q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanP6) / (13 : Rat))) = q11EdgeS005G034082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanH0) + ((q11EdgeS005G034082F04AtanDown * q11EdgeS005G034082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G034082F04AtanUp - q11EdgeS005G034082F04AtanDown)) = q11EdgeS005G034082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c8b300473ae8144d : q11EdgeS005G034082F04AtanShifted.lo = N3.frac (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db320e634397a034 : q11EdgeS005G034082F04AtanShifted.hi = N3.frac (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanShifted_exact : atanS q11EdgeS005G034082F04AtanReduced = q11EdgeS005G034082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082F04AtanReduced q11EdgeS005G034082F04AtanRatio q11EdgeS005G034082F04AtanIndex q11EdgeS005G034082F04AtanSeries q11EdgeS005G034082F04AtanShifted
    q11EdgeS005G034082F04AtanIndex_exact q11EdgeS005G034082F04AtanRatio_exact q11EdgeS005G034082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F04AtanSeries.lo = N3.frac (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d13f4d92eb27af0
  have hBridge5 : q11EdgeS005G034082F04AtanSeries.hi = N3.frac (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eed78439c8a31e95
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G034082F04AtanSeries.lo) = N3.frac (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G034082F04AtanSeries.hi) = N3.frac (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G034082F04AtanShifted.lo = N3.frac (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8b300473ae8144d
  have hBridge17 : q11EdgeS005G034082F04AtanShifted.hi = N3.frac (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db320e634397a034
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G034082F04AtanSeries.lo) = q11EdgeS005G034082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G034082F04AtanSeries.hi) = q11EdgeS005G034082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G034082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_006fdbbec3eb5637 : q11EdgeS005G034082F04AtanPositive.lo = N3.frac (540496081617367506538951395752494626233794911271032393842052082742013851061858885360324816116807412427096056103264778612162299685955505797688115301265207444050992913382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0999e84380cf229 : q11EdgeS005G034082F04AtanPositive.hi = N3.frac (540496081617694959631872587581461686282540555140871370378490817217735688599724342139349415061695737922645865904704826086004486980408505500140111668067521697843866247431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F04AtanPositive_exact : atanP q11EdgeS005G034082F04AtanMagnitude = q11EdgeS005G034082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082F04AtanMagnitude q11EdgeS005G034082F04AtanReduced q11EdgeS005G034082F04AtanShifted q11EdgeS005G034082F04AtanPositive
    q11EdgeS005G034082F04AtanReduced_exact q11EdgeS005G034082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F04AtanMagnitude = N3.frac (1213591276389880360616869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 84305063489450000000000 < (1213591276389880360616869 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082F04AtanShifted.lo = N3.frac (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8b300473ae8144d
  have hBridge24 : q11EdgeS005G034082F04AtanShifted.hi = N3.frac (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db320e634397a034
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1308996448528798543536024906039319764983287357786162823830181142476454162804430986559617893830983345245212631050403535943758618013433059755262168625653820461 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (540496081617367506538951395752494626233794911271032393842052082742013851061858885360324816116807412427096056103264778612162299685955505797688115301265207444050992913382471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082F04AtanShifted.hi) = N3.frac (540496081617367506538951395752494626233794911271032393842052082742013851061858885360324816116807412427096056103264778612162299685955505797688115301265207444050992913382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1308996448511630570912246247033687861841847987595052581235965150612695393102246436376062822659013387311949579770308600712852830829392232730457463955358667731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (540496081617694959631872587581461686282540555140871370378490817217735688599724342139349415061695737922645865904704826086004486980408505500140111668067521697843866247431097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082F04AtanShifted.lo) = N3.frac (540496081617694959631872587581461686282540555140871370378490817217735688599724342139349415061695737922645865904704826086004486980408505500140111668067521697843866247431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082F04AtanPositive.lo = N3.frac (540496081617367506538951395752494626233794911271032393842052082742013851061858885360324816116807412427096056103264778612162299685955505797688115301265207444050992913382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_006fdbbec3eb5637
  have hBridge46 : q11EdgeS005G034082F04AtanPositive.hi = N3.frac (540496081617694959631872587581461686282540555140871370378490817217735688599724342139349415061695737922645865904704826086004486980408505500140111668067521697843866247431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0999e84380cf229
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (540496081617367506538951395752494626233794911271032393842052082742013851061858885360324816116807412427096056103264778612162299685955505797688115301265207444050992913382471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (540496081617367506538951395752494626233794911271032393842052082742013851061858885360324816116807412427096056103264778612162299685955505797688115301265207444050992913382471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082F04AtanShifted.hi) = q11EdgeS005G034082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (540496081617694959631872587581461686282540555140871370378490817217735688599724342139349415061695737922645865904704826086004486980408505500140111668067521697843866247431097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (540496081617694959631872587581461686282540555140871370378490817217735688599724342139349415061695737922645865904704826086004486980408505500140111668067521697843866247431097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082F04AtanShifted.lo) = q11EdgeS005G034082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082F04AtanValue_exact : atanI q11EdgeS005G034082F04AtanArgument = q11EdgeS005G034082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082F04AtanArgument q11EdgeS005G034082F04AtanMagnitude q11EdgeS005G034082F04AtanPositive q11EdgeS005G034082F04AtanValue
    q11EdgeS005G034082F04AtanMagnitude_exact q11EdgeS005G034082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F04AtanArgument = N3.frac (1213591276389880360616869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 84305063489450000000000 ≤ (1213591276389880360616869 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G034082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082F04AtanPositive.lo = N3.frac (540496081617367506538951395752494626233794911271032393842052082742013851061858885360324816116807412427096056103264778612162299685955505797688115301265207444050992913382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_006fdbbec3eb5637
  have hBridge10 : q11EdgeS005G034082F04AtanPositive.hi = N3.frac (540496081617694959631872587581461686282540555140871370378490817217735688599724342139349415061695737922645865904704826086004486980408505500140111668067521697843866247431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0999e84380cf229
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1650851091149 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (540496081617367506538951395752494626233794911271032393842052082742013851061858885360324816116807412427096056103264778612162299685955505797688115301265207444050992913382471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 152121681071437373293742801315152260992213457662357600895324539854078148313000927996606057045531382851773712178813481487295862055386941239634235021814865742201263275114496 rfl
  have hInt13 : (540496081617367506538951395752494626233794911271032393842052082742013851061858885360324816116807412427096056103264778612162299685955505797688115301265207444050992913382471 : Int) * 1099511627776 < ((1650851091149 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 207863377357961334066472359557892670188447286878682080360229316776513518823348108440691065290455806500915962348837747513217300349665323238117677881660334257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS005G034082F04AtanPositive.lo) = N3.frac (1650851091149) 1099511627776 := root129_rdn_cert (1650851091149 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1650851091151 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (540496081617694959631872587581461686282540555140871370378490817217735688599724342139349415061695737922645865904704826086004486980408505500140111668067521697843866247431097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 152175105860104076687050423323568128127401675710941441138138227071754900763762610999043814860437412367629984490102385551065818019372860525532835310028607210190240871350271 rfl
  have hInt17 : (540496081617694959631872587581461686282540555140871370378490817217735688599724342139349415061695737922645865904704826086004486980408505500140111668067521697843866247431097 : Int) * 1099511627776 ≤ (1650851091151 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 207809952569294630673164737549476803053259068830098240117415629558836766372586425438253307475549776985059690037548843449447344385679403952219077593446592789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS005G034082F04AtanPositive.hi) = N3.frac (1650851091151) 1099511627776 := root129_rup_cert (1650851091151 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G034082F04AtanValue.lo = N3.frac (1650851091149) (1099511627776) := by simp only [q11EdgeS005G034082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G034082F04AtanValue.hi = N3.frac (1650851091151) (1099511627776) := by simp only [q11EdgeS005G034082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1650851091149 : Int) * 1099511627776 = (1650851091149 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G034082F04AtanPositive.lo) = q11EdgeS005G034082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1650851091151 : Int) * 1099511627776 = (1650851091151 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G034082F04AtanPositive.hi) = q11EdgeS005G034082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G034082F04 : EV := ⟨⟨((1419684814153 : Rat) / 549755813888), ((354921203539 : Rat) / 137438953472)⟩, ⟨((3261428548667 : Rat) / 2199023255552), ((3261428548669 : Rat) / 2199023255552)⟩, ⟨((1650851091149 : Rat) / 1099511627776), ((1650851091151 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G034082F04AtU_exact : edge q11EdgeS005G034082F04U q11EdgeS005G034082Y = q11EdgeS005G034082F04 := by
  refine q11Edge082_exact q11EdgeS005G034082F04U q11EdgeS005G034082Y q11EdgeS005G034082F04LogArgument q11EdgeS005G034082F04AtanArgument q11EdgeS005G034082F04LogValue q11EdgeS005G034082F04AtanValue q11EdgeS005G034082F04
    q11EdgeS005G034082F04LogArgument_exact q11EdgeS005G034082F04AtanArgument_exact q11EdgeS005G034082F04LogValue_exact q11EdgeS005G034082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F04U = N3.frac (1213591276389880360616869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 276060572069952724405000 ≤ (1213591276389880360616869 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G034082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082F04LogValue.lo = N3.frac (3261428548667) (1099511627776) := by simp only [q11EdgeS005G034082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082F04LogValue.hi = N3.frac (3261428548669) (1099511627776) := by simp only [q11EdgeS005G034082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3261428548667 : Int) * (2199023255552 : Int) = (3261428548667 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.lo) = N3.frac (3261428548667) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3261428548669 : Int) * (2199023255552 : Int) = (3261428548669 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.hi) = N3.frac (3261428548669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082F04AtanValue.lo = N3.frac (1650851091149) (1099511627776) := by simp only [q11EdgeS005G034082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082F04AtanValue.hi = N3.frac (1650851091151) (1099511627776) := by simp only [q11EdgeS005G034082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3261428548667 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1062405293115 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.lo) - (1 : Rat)) = N3.frac (1062405293115) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (121412723584562992699962988429312000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1213591276389880360616869 : Int) * (1062405293115 : Int) * (121412723584562992699962988429312000 : Int) = (257865159142959564708189322431711387 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.lo) - (1 : Rat))) = N3.frac (257865159142959564708189322431711387) (121412723584562992699962988429312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (36482188577092245402633109504 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (1650851091149 : Int) * (36482188577092245402633109504 : Int) = (16727777169584645907437265625 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082F04AtanValue.lo) = N3.frac (16727777169584645907437265625) (36482188577092245402633109504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (121412723584562992699962988429312000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (36482188577092245402633109504 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (121412723584562992699962988429312000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((257865159142959564708189322431711387 : Int) * 36482188577092245402633109504 + (16727777169584645907437265625 : Int) * 121412723584562992699962988429312000) * (121412723584562992699962988429312000 : Int) = (313535201563337266288140542431711387 : Int) * 121412723584562992699962988429312000 * 36482188577092245402633109504 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F04AtanValue.lo)) = N3.frac (313535201563337266288140542431711387) (121412723584562992699962988429312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3261428548669 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1062405293117 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.hi) - (1 : Rat)) = N3.frac (1062405293117) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1213591276389880360616869 : Int) * (1062405293117 : Int) * (607063617922814963499814942146560000 : Int) = (1289325795717225006093726372879790673 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.hi) - (1 : Rat))) = N3.frac (1289325795717225006093726372879790673) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (1650851091151 : Int) * (474268451502199190234230423552 : Int) = (217461103204863850120088984375 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082F04AtanValue.hi) = N3.frac (217461103204863850120088984375) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1289325795717225006093726372879790673 : Int) * 474268451502199190234230423552 + (217461103204863850120088984375 : Int) * 607063617922814963499814942146560000) * (607063617922814963499814942146560000 : Int) = (1567676007819450734247440272879790673 : Int) * 607063617922814963499814942146560000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F04AtanValue.hi)) = N3.frac (1567676007819450734247440272879790673) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (121412723584562992699962988429312000 : Nat) := by decide +kernel
  have hInt79 : (2839369628306 : Int) * 121412723584562992699962988429312000 ≤ (313535201563337266288140542431711387 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (313535201563337266288140542431711387 : Int) * 1099511627776 < ((2839369628306 : Int)+1) * 121412723584562992699962988429312000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F04AtanValue.lo))) = N3.frac (2839369628306) 1099511627776 := root129_rdn_cert (2839369628306 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt83 : ((2839369628312 : Int)-1) * 607063617922814963499814942146560000 < (1567676007819450734247440272879790673 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1567676007819450734247440272879790673 : Int) * 1099511627776 ≤ (2839369628312 : Int) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F04AtanValue.hi))) = N3.frac (2839369628312) 1099511627776 := root129_rup_cert (2839369628312 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082F04.g.lo = N3.frac (1419684814153) (549755813888) := by simp only [q11EdgeS005G034082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2839369628306 : Int) * 549755813888 = (1419684814153 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F04AtanValue.lo))) = q11EdgeS005G034082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082F04.g.hi = N3.frac (354921203539) (137438953472) := by simp only [q11EdgeS005G034082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2839369628312 : Int) * 137438953472 = (354921203539 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F04AtanValue.hi))) = q11EdgeS005G034082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082F04.l.lo = N3.frac (3261428548667) (2199023255552) := by simp only [q11EdgeS005G034082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3261428548667 : Int) * 2199023255552 = (3261428548667 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.lo) = q11EdgeS005G034082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082F04.l.hi = N3.frac (3261428548669) (2199023255552) := by simp only [q11EdgeS005G034082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3261428548669 : Int) * 2199023255552 = (3261428548669 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F04LogValue.hi) = q11EdgeS005G034082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082F04.a.lo = N3.frac (1650851091149) (1099511627776) := by simp only [q11EdgeS005G034082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1650851091149 : Int) * 1099511627776 = (1650851091149 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082F04AtanValue.lo = q11EdgeS005G034082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082F04.a.hi = N3.frac (1650851091151) (1099511627776) := by simp only [q11EdgeS005G034082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1650851091151 : Int) * 1099511627776 = (1650851091151 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082F04AtanValue.hi = q11EdgeS005G034082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082F04_exact : edge (q11EdgeS005G034082X + frequencyEdge 4) q11EdgeS005G034082Y = q11EdgeS005G034082F04 := by
  rw [q11EdgeS005G034082F04U_exact]
  exact q11EdgeS005G034082F04AtU_exact

end Li2Lean.P0.Q11Data
end
