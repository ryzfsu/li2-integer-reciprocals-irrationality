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

def q11EdgeS005G034082P07U : Rat := ((-42406180187950464270157 : Rat) / 34507571508744090550625)
def q11EdgeS005G034082P07LogArgument : Rat := ((1909336363913550526458402611450063078680804649 : Rat) / 1190772491431086909832792233932529415687890625)
def q11EdgeS005G034082P07AtanArgument : Rat := ((-42406180187950464270157 : Rat) / 10538132936181250000000)
theorem q11EdgeS005G034082P07U_exact : q11EdgeS005G034082X - pinnedEdge 7 = q11EdgeS005G034082P07U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34507571508744090550625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 32 - (36 : Int) * 276060572069952724405000) * (34507571508744090550625 : Int) = (-42406180187950464270157 : Int) * 276060572069952724405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X - pinnedEdge 7) = N3.frac (-42406180187950464270157) (34507571508744090550625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082P07U = N3.frac (-42406180187950464270157) (34507571508744090550625) := by simp only [q11EdgeS005G034082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (34507571508744090550625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (34507571508744090550625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-42406180187950464270157 : Int) * 34507571508744090550625 = (-42406180187950464270157 : Int) * 34507571508744090550625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X - pinnedEdge 7) = q11EdgeS005G034082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082P07LogArgument_exact : q11EdgeS005G034082P07U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082P07LogArgument := by
  have hBridge1 : q11EdgeS005G034082P07U = N3.frac (-42406180187950464270157) (34507571508744090550625) := by simp only [q11EdgeS005G034082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34507571508744090550625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34507571508744090550625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1190772491431086909832792233932529415687890625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42406180187950464270157 : Int) * (-42406180187950464270157 : Int) * (1190772491431086909832792233932529415687890625 : Int) = (1798284118132922473173069759887563078680804649 : Int) * 34507571508744090550625 * 34507571508744090550625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P07U * q11EdgeS005G034082P07U) = N3.frac (1798284118132922473173069759887563078680804649) (1190772491431086909832792233932529415687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07U ^ 2) = (q11EdgeS005G034082P07U * q11EdgeS005G034082P07U) := pow_two q11EdgeS005G034082P07U
  have hBridge8 : (q11EdgeS005G034082P07U ^ 2) = N3.frac (1798284118132922473173069759887563078680804649) (1190772491431086909832792233932529415687890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16861012697890000000 : Int) * (16861012697890000000 : Int) * (3048377578063582489171948118867275304161 : Int) = (284293749198407816410452100000000000000 : Int) * 55212114413990544881 * 55212114413990544881 := by decide +kernel
  have hBridge14 : (q11EdgeS005G034082Y * q11EdgeS005G034082Y) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G034082Y ^ 2) = (q11EdgeS005G034082Y * q11EdgeS005G034082Y) := pow_two q11EdgeS005G034082Y
  have hBridge16 : (q11EdgeS005G034082Y ^ 2) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := hBridge15.trans hBridge14
  have hInt17 : (1190772491431086909832792233932529415687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1190772491431086909832792233932529415687890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1798284118132922473173069759887563078680804649 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 1190772491431086909832792233932529415687890625) * (1190772491431086909832792233932529415687890625 : Int) = (1909336363913550526458402611450063078680804649 : Int) * 1190772491431086909832792233932529415687890625 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082P07U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (1909336363913550526458402611450063078680804649) (1190772491431086909832792233932529415687890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082P07LogArgument = N3.frac (1909336363913550526458402611450063078680804649) (1190772491431086909832792233932529415687890625) := by simp only [q11EdgeS005G034082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1190772491431086909832792233932529415687890625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1190772491431086909832792233932529415687890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1909336363913550526458402611450063078680804649 : Int) * 1190772491431086909832792233932529415687890625 = (1909336363913550526458402611450063078680804649 : Int) * 1190772491431086909832792233932529415687890625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082P07U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082P07AtanArgument_exact : q11EdgeS005G034082P07U / q11EdgeS005G034082Y = q11EdgeS005G034082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G034082P07U = N3.frac (-42406180187950464270157) (34507571508744090550625) := by simp only [q11EdgeS005G034082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (34507571508744090550625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10538132936181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42406180187950464270157 : Int) * 55212114413990544881 * (10538132936181250000000 : Int) = (-42406180187950464270157 : Int) * 34507571508744090550625 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P07U / q11EdgeS005G034082Y) = N3.frac (-42406180187950464270157) (10538132936181250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082P07AtanArgument = N3.frac (-42406180187950464270157) (10538132936181250000000) := by simp only [q11EdgeS005G034082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10538132936181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10538132936181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-42406180187950464270157 : Int) * 10538132936181250000000 = (-42406180187950464270157 : Int) * 10538132936181250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P07U / q11EdgeS005G034082Y) = q11EdgeS005G034082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082P07LogK : Int := 1
def q11EdgeS005G034082P07LogDown : Rat := ((881502364459 : Rat) / 1099511627776)
def q11EdgeS005G034082P07LogUp : Rat := ((220375591115 : Rat) / 274877906944)
def q11EdgeS005G034082P07LogY : Rat := ((-218009263317 : Rat) / 1981013992235)
theorem q11EdgeS005G034082P07LogK_exact : logRed q11EdgeS005G034082P07LogArgument = q11EdgeS005G034082P07LogK := by
  have hBridge1 : q11EdgeS005G034082P07LogArgument = N3.frac (1909336363913550526458402611450063078680804649) (1190772491431086909832792233932529415687890625) := by simp only [q11EdgeS005G034082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1190772491431086909832792233932529415687890625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (311777721151790525750072962229415058571932224 : Int) * 1909336363913550526458402611450063078680804649 + (-499917948001793829897669029718319107721458431 : Int) * 1190772491431086909832792233932529415687890625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082P07LogArgument.num = (1909336363913550526458402611450063078680804649 : Int) ∧ q11EdgeS005G034082P07LogArgument.den = (1190772491431086909832792233932529415687890625 : Nat) := N3.canonical hInt2 (311777721151790525750072962229415058571932224) (-499917948001793829897669029718319107721458431) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1909336363913550526458402611450063078680804649 := by decide +kernel
  have hInt6 : (1909336363913550526458402611450063078680804649 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1909336363913550526458402611450063078680804649 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1190772491431086909832792233932529415687890625 := by decide +kernel
  have hInt9 : (1190772491431086909832792233932529415687890625 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1190772491431086909832792233932529415687890625 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1190772491431086909832792233932529415687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2381544982862173819665584467865058831375781250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1909336363913550526458402611450063078680804649 : Int) * 1 * (2381544982862173819665584467865058831375781250 : Int) = (1909336363913550526458402611450063078680804649 : Int) * 1190772491431086909832792233932529415687890625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P07LogArgument / pow2z (1 : Int)) = N3.frac (1909336363913550526458402611450063078680804649) (2381544982862173819665584467865058831375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2381544982862173819665584467865058831375781250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1909336363913550526458402611450063078680804649 : Int) * 3 ≤ (4 : Int) * 2381544982862173819665584467865058831375781250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G034082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2381544982862173819665584467865058831375781250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2381544982862173819665584467865058831375781250 ≤ (1909336363913550526458402611450063078680804649 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G034082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 149 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1909336363913550526458402611450063078680804649 : Int) - (Nat.log2 1190772491431086909832792233932529415687890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G034082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G034082P07LogDown_exact : rdn (q11EdgeS005G034082P07LogArgument / pow2z q11EdgeS005G034082P07LogK) = q11EdgeS005G034082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G034082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G034082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P07LogArgument = N3.frac (1909336363913550526458402611450063078680804649) (1190772491431086909832792233932529415687890625) := by simp only [q11EdgeS005G034082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1190772491431086909832792233932529415687890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2381544982862173819665584467865058831375781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1909336363913550526458402611450063078680804649 : Int) * 1 * (2381544982862173819665584467865058831375781250 : Int) = (1909336363913550526458402611450063078680804649 : Int) * 1190772491431086909832792233932529415687890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P07LogArgument / pow2z q11EdgeS005G034082P07LogK) = N3.frac (1909336363913550526458402611450063078680804649) (2381544982862173819665584467865058831375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2381544982862173819665584467865058831375781250 : Nat) := by decide +kernel
  have hInt17 : (881502364459 : Int) * 2381544982862173819665584467865058831375781250 ≤ (1909336363913550526458402611450063078680804649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1909336363913550526458402611450063078680804649 : Int) * 1099511627776 < ((881502364459 : Int)+1) * 2381544982862173819665584467865058831375781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G034082P07LogArgument / pow2z q11EdgeS005G034082P07LogK)) = N3.frac (881502364459) 1099511627776 := root129_rdn_cert (881502364459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082P07LogDown = N3.frac (881502364459) (1099511627776) := by simp only [q11EdgeS005G034082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (881502364459 : Int) * 1099511627776 = (881502364459 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G034082P07LogArgument / pow2z q11EdgeS005G034082P07LogK)) = q11EdgeS005G034082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082P07LogUp_exact : rup (q11EdgeS005G034082P07LogArgument / pow2z q11EdgeS005G034082P07LogK) = q11EdgeS005G034082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G034082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G034082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P07LogArgument = N3.frac (1909336363913550526458402611450063078680804649) (1190772491431086909832792233932529415687890625) := by simp only [q11EdgeS005G034082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1190772491431086909832792233932529415687890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2381544982862173819665584467865058831375781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1909336363913550526458402611450063078680804649 : Int) * 1 * (2381544982862173819665584467865058831375781250 : Int) = (1909336363913550526458402611450063078680804649 : Int) * 1190772491431086909832792233932529415687890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P07LogArgument / pow2z q11EdgeS005G034082P07LogK) = N3.frac (1909336363913550526458402611450063078680804649) (2381544982862173819665584467865058831375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2381544982862173819665584467865058831375781250 : Nat) := by decide +kernel
  have hInt17 : ((881502364460 : Int)-1) * 2381544982862173819665584467865058831375781250 < (1909336363913550526458402611450063078680804649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1909336363913550526458402611450063078680804649 : Int) * 1099511627776 ≤ (881502364460 : Int) * 2381544982862173819665584467865058831375781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G034082P07LogArgument / pow2z q11EdgeS005G034082P07LogK)) = N3.frac (881502364460) 1099511627776 := root129_rup_cert (881502364460 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082P07LogUp = N3.frac (220375591115) (274877906944) := by simp only [q11EdgeS005G034082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (881502364460 : Int) * 274877906944 = (220375591115 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G034082P07LogArgument / pow2z q11EdgeS005G034082P07LogK)) = q11EdgeS005G034082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082P07LogY_exact : logCoordinate q11EdgeS005G034082P07LogDown = q11EdgeS005G034082P07LogY := by
  have hBridge1 : q11EdgeS005G034082P07LogDown = N3.frac (881502364459) (1099511627776) := by simp only [q11EdgeS005G034082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((881502364459 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-218009263317 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082P07LogDown - (1 : Rat)) = N3.frac (-218009263317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((881502364459 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1981013992235 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P07LogDown + (1 : Rat)) = N3.frac (1981013992235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-218009263317 : Int) * 1099511627776 * (1981013992235 : Int) = (-218009263317 : Int) * 1099511627776 * (1981013992235 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082P07LogDown - (1 : Rat)) / (q11EdgeS005G034082P07LogDown + (1 : Rat))) = N3.frac (-218009263317) (1981013992235) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082P07LogDown = ((q11EdgeS005G034082P07LogDown - (1 : Rat)) / (q11EdgeS005G034082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082P07LogDown = N3.frac (-218009263317) (1981013992235) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-218009263317 : Int) * 1981013992235 = (-218009263317 : Int) * 1981013992235 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082P07LogDown = q11EdgeS005G034082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082P07LogH0 : Rat := ((71966213243702880587065283156447725417463695011351114455074673632132370967473692644361657165030851011414247977402038321419068 : Rat) / 71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125)
def q11EdgeS005G034082P07LogH1 : Rat := ((18397670020848535491779332075032027556084528672356063063779759883036224888275426053920630474956954061 : Rat) / 54791390766776611484596495702745672197856862364312925557649640513276937529161709943524170854840234375)
def q11EdgeS005G034082P07LogH2 : Rat := ((938906111778293708453183983579749484928775875382029713096285638191641328608 : Rat) / 4653888600623484317458794814768304044241762163545700505553363401350092703125)
def q11EdgeS005G034082P07LogH3 : Rat := ((171023081176644781994194093746923003275140600119047 : Rat) / 1185880416827064830886205964301453273685887150648125)
def q11EdgeS005G034082P07LogH4 : Rat := ((43596333161767568419829876 : Rat) / 388517227305654411389227275)
def q11EdgeS005G034082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P07LogP1 : Rat := ((47528038892021041842489 : Rat) / 3924416437430852640295225)
def q11EdgeS005G034082P07LogP2 : Rat := ((2258914480921464742680353502923511331885715121 : Rat) / 15401044374377465336184493042876016541375157800625)
def q11EdgeS005G034082P07LogP3 : Rat := ((107361775302984900010422284267951729197150343896580831752925207576169 : Rat) / 60440111696408887239724607984003948626516391734359746825368355861689515625)
def q11EdgeS005G034082P07LogP4 : Rat := ((5102694632116690500949346350548254254624755303244290217338661836814734946347563377568044641 : Rat) / 237192167821543772660590890488076503021025378200488855227920521702497565061306103651619787250390625)
def q11EdgeS005G034082P07LogP5 : Rat := ((242521068929349068508165961473024632387385584263397617427498086300808723627818816632704235368279909403215642551449 : Rat) / 930840842228723735907474353835365050379653746297059090200825966543663349049427792378697755011514123484321718503496572265625)
def q11EdgeS005G034082P07LogP6 : Rat := ((11526550796208618418432759511449336035353251485808017628648845685714296723745142595884477073914945213145012097808563836495176515936716561 : Rat) / 3653007101874382377296216058440833681620791525767659044220698464579937792974470629037625265481036277973304999114989258304604306814915088047119140625)
theorem q11EdgeS005G034082P07LogH6_exact : hsum (q11EdgeS005G034082P07LogY ^ 2) 6 0 = q11EdgeS005G034082P07LogH6 := by
  have hBridge1 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge8 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082P07LogH5_exact : hsum (q11EdgeS005G034082P07LogY ^ 2) 5 1 = q11EdgeS005G034082P07LogH5 := by
  have hBridge1 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge8 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (47528038892021041842489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3924416437430852640295225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH6)) = q11EdgeS005G034082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P07LogY ^ 2) 5 0 q11EdgeS005G034082P07LogH6 q11EdgeS005G034082P07LogH5 q11EdgeS005G034082P07LogH6_exact hBridge32
theorem q11EdgeS005G034082P07LogH4_exact : hsum (q11EdgeS005G034082P07LogY ^ 2) 4 2 = q11EdgeS005G034082P07LogH4 := by
  have hBridge1 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge8 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P07LogH4 = N3.frac (43596333161767568419829876) (388517227305654411389227275) := by simp only [q11EdgeS005G034082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43168580811739379043247475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (47528038892021041842489 : Int) * (1 : Int) * (43168580811739379043247475 : Int) = (47528038892021041842489 : Int) * 3924416437430852640295225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH5) = N3.frac (47528038892021041842489) (43168580811739379043247475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43168580811739379043247475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (388517227305654411389227275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43168580811739379043247475 + (47528038892021041842489 : Int) * 9) * (388517227305654411389227275 : Int) = (43596333161767568419829876 : Int) * 9 * 43168580811739379043247475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH5)) = N3.frac (43596333161767568419829876) (388517227305654411389227275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (388517227305654411389227275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (388517227305654411389227275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43596333161767568419829876 : Int) * 388517227305654411389227275 = (43596333161767568419829876 : Int) * 388517227305654411389227275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH5)) = q11EdgeS005G034082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P07LogY ^ 2) 4 1 q11EdgeS005G034082P07LogH5 q11EdgeS005G034082P07LogH4 q11EdgeS005G034082P07LogH5_exact hBridge32
theorem q11EdgeS005G034082P07LogH3_exact : hsum (q11EdgeS005G034082P07LogY ^ 2) 3 3 = q11EdgeS005G034082P07LogH3 := by
  have hBridge1 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge8 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P07LogH3 = N3.frac (171023081176644781994194093746923003275140600119047) (1185880416827064830886205964301453273685887150648125) := by simp only [q11EdgeS005G034082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P07LogH4 = N3.frac (43596333161767568419829876) (388517227305654411389227275) := by simp only [q11EdgeS005G034082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (388517227305654411389227275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (169411488118152118698029423471636181955126735806875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (47528038892021041842489 : Int) * (43596333161767568419829876 : Int) * (169411488118152118698029423471636181955126735806875 : Int) = (230227579784666185166381467898117331430552044596 : Int) * 3924416437430852640295225 * 388517227305654411389227275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH4) = N3.frac (230227579784666185166381467898117331430552044596) (169411488118152118698029423471636181955126735806875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (169411488118152118698029423471636181955126735806875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1185880416827064830886205964301453273685887150648125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 169411488118152118698029423471636181955126735806875 + (230227579784666185166381467898117331430552044596 : Int) * 7) * (1185880416827064830886205964301453273685887150648125 : Int) = (171023081176644781994194093746923003275140600119047 : Int) * 7 * 169411488118152118698029423471636181955126735806875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH4)) = N3.frac (171023081176644781994194093746923003275140600119047) (1185880416827064830886205964301453273685887150648125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1185880416827064830886205964301453273685887150648125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1185880416827064830886205964301453273685887150648125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (171023081176644781994194093746923003275140600119047 : Int) * 1185880416827064830886205964301453273685887150648125 = (171023081176644781994194093746923003275140600119047 : Int) * 1185880416827064830886205964301453273685887150648125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH4)) = q11EdgeS005G034082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P07LogY ^ 2) 3 2 q11EdgeS005G034082P07LogH4 q11EdgeS005G034082P07LogH3 q11EdgeS005G034082P07LogH4_exact hBridge32
theorem q11EdgeS005G034082P07LogH2_exact : hsum (q11EdgeS005G034082P07LogY ^ 2) 2 4 = q11EdgeS005G034082P07LogH2 := by
  have hBridge1 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge8 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P07LogH2 = N3.frac (938906111778293708453183983579749484928775875382029713096285638191641328608) (4653888600623484317458794814768304044241762163545700505553363401350092703125) := by simp only [q11EdgeS005G034082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P07LogH3 = N3.frac (171023081176644781994194093746923003275140600119047) (1185880416827064830886205964301453273685887150648125) := by simp only [q11EdgeS005G034082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1185880416827064830886205964301453273685887150648125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4653888600623484317458794814768304044241762163545700505553363401350092703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (47528038892021041842489 : Int) * (171023081176644781994194093746923003275140600119047 : Int) * (4653888600623484317458794814768304044241762163545700505553363401350092703125 : Int) = (8128391653596844961425020626088676080423442672889611985612957921622787983 : Int) * 3924416437430852640295225 * 1185880416827064830886205964301453273685887150648125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH3) = N3.frac (8128391653596844961425020626088676080423442672889611985612957921622787983) (4653888600623484317458794814768304044241762163545700505553363401350092703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4653888600623484317458794814768304044241762163545700505553363401350092703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4653888600623484317458794814768304044241762163545700505553363401350092703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4653888600623484317458794814768304044241762163545700505553363401350092703125 + (8128391653596844961425020626088676080423442672889611985612957921622787983 : Int) * 5) * (4653888600623484317458794814768304044241762163545700505553363401350092703125 : Int) = (938906111778293708453183983579749484928775875382029713096285638191641328608 : Int) * 5 * 4653888600623484317458794814768304044241762163545700505553363401350092703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH3)) = N3.frac (938906111778293708453183983579749484928775875382029713096285638191641328608) (4653888600623484317458794814768304044241762163545700505553363401350092703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4653888600623484317458794814768304044241762163545700505553363401350092703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4653888600623484317458794814768304044241762163545700505553363401350092703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (938906111778293708453183983579749484928775875382029713096285638191641328608 : Int) * 4653888600623484317458794814768304044241762163545700505553363401350092703125 = (938906111778293708453183983579749484928775875382029713096285638191641328608 : Int) * 4653888600623484317458794814768304044241762163545700505553363401350092703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH3)) = q11EdgeS005G034082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P07LogY ^ 2) 2 3 q11EdgeS005G034082P07LogH3 q11EdgeS005G034082P07LogH2 q11EdgeS005G034082P07LogH3_exact hBridge32
theorem q11EdgeS005G034082P07LogH1_exact : hsum (q11EdgeS005G034082P07LogY ^ 2) 1 5 = q11EdgeS005G034082P07LogH1 := by
  have hBridge1 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge8 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P07LogH1 = N3.frac (18397670020848535491779332075032027556084528672356063063779759883036224888275426053920630474956954061) (54791390766776611484596495702745672197856862364312925557649640513276937529161709943524170854840234375) := by simp only [q11EdgeS005G034082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P07LogH2 = N3.frac (938906111778293708453183983579749484928775875382029713096285638191641328608) (4653888600623484317458794814768304044241762163545700505553363401350092703125) := by simp only [q11EdgeS005G034082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4653888600623484317458794814768304044241762163545700505553363401350092703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18263796922258870494865498567581890732618954121437641852549880171092312509720569981174723618280078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (47528038892021041842489 : Int) * (938906111778293708453183983579749484928775875382029713096285638191641328608 : Int) * (18263796922258870494865498567581890732618954121437641852549880171092312509720569981174723618280078125 : Int) = (44624366196554998971277835816712274488524850306140403743293237314637459518285357581968952225625312 : Int) * 3924416437430852640295225 * 4653888600623484317458794814768304044241762163545700505553363401350092703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH2) = N3.frac (44624366196554998971277835816712274488524850306140403743293237314637459518285357581968952225625312) (18263796922258870494865498567581890732618954121437641852549880171092312509720569981174723618280078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18263796922258870494865498567581890732618954121437641852549880171092312509720569981174723618280078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (54791390766776611484596495702745672197856862364312925557649640513276937529161709943524170854840234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18263796922258870494865498567581890732618954121437641852549880171092312509720569981174723618280078125 + (44624366196554998971277835816712274488524850306140403743293237314637459518285357581968952225625312 : Int) * 3) * (54791390766776611484596495702745672197856862364312925557649640513276937529161709943524170854840234375 : Int) = (18397670020848535491779332075032027556084528672356063063779759883036224888275426053920630474956954061 : Int) * 3 * 18263796922258870494865498567581890732618954121437641852549880171092312509720569981174723618280078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH2)) = N3.frac (18397670020848535491779332075032027556084528672356063063779759883036224888275426053920630474956954061) (54791390766776611484596495702745672197856862364312925557649640513276937529161709943524170854840234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54791390766776611484596495702745672197856862364312925557649640513276937529161709943524170854840234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (54791390766776611484596495702745672197856862364312925557649640513276937529161709943524170854840234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18397670020848535491779332075032027556084528672356063063779759883036224888275426053920630474956954061 : Int) * 54791390766776611484596495702745672197856862364312925557649640513276937529161709943524170854840234375 = (18397670020848535491779332075032027556084528672356063063779759883036224888275426053920630474956954061 : Int) * 54791390766776611484596495702745672197856862364312925557649640513276937529161709943524170854840234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH2)) = q11EdgeS005G034082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P07LogY ^ 2) 1 4 q11EdgeS005G034082P07LogH2 q11EdgeS005G034082P07LogH1 q11EdgeS005G034082P07LogH2_exact hBridge32
theorem q11EdgeS005G034082P07LogH0_exact : hsum (q11EdgeS005G034082P07LogY ^ 2) 0 6 = q11EdgeS005G034082P07LogH0 := by
  have hBridge1 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge8 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P07LogH0 = N3.frac (71966213243702880587065283156447725417463695011351114455074673632132370967473692644361657165030851011414247977402038321419068) (71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125) := by simp only [q11EdgeS005G034082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P07LogH1 = N3.frac (18397670020848535491779332075032027556084528672356063063779759883036224888275426053920630474956954061) (54791390766776611484596495702745672197856862364312925557649640513276937529161709943524170854840234375) := by simp only [q11EdgeS005G034082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (54791390766776611484596495702745672197856862364312925557649640513276937529161709943524170854840234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (47528038892021041842489 : Int) * (18397670020848535491779332075032027556084528672356063063779759883036224888275426053920630474956954061 : Int) * (71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125 : Int) = (291468392091152922189757911124616538230356546477564509611074208270293090667752631201930029144263503121475652632802256965943 : Int) * 3924416437430852640295225 * 54791390766776611484596495702745672197856862364312925557649640513276937529161709943524170854840234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH1) = N3.frac (291468392091152922189757911124616538230356546477564509611074208270293090667752631201930029144263503121475652632802256965943) (71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125 + (291468392091152922189757911124616538230356546477564509611074208270293090667752631201930029144263503121475652632802256965943 : Int) * 1) * (71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125 : Int) = (71966213243702880587065283156447725417463695011351114455074673632132370967473692644361657165030851011414247977402038321419068 : Int) * 1 * 71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH1)) = N3.frac (71966213243702880587065283156447725417463695011351114455074673632132370967473692644361657165030851011414247977402038321419068) (71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71966213243702880587065283156447725417463695011351114455074673632132370967473692644361657165030851011414247977402038321419068 : Int) * 71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125 = (71966213243702880587065283156447725417463695011351114455074673632132370967473692644361657165030851011414247977402038321419068 : Int) * 71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P07LogY ^ 2) * q11EdgeS005G034082P07LogH1)) = q11EdgeS005G034082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P07LogY ^ 2) 0 5 q11EdgeS005G034082P07LogH1 q11EdgeS005G034082P07LogH0 q11EdgeS005G034082P07LogH1_exact hBridge32
theorem q11EdgeS005G034082P07LogP0_exact : (q11EdgeS005G034082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P07LogP0 := by
  have hBridge1 : q11EdgeS005G034082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082P07LogP1_exact : (q11EdgeS005G034082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P07LogP1 := by
  have hBridge1 : q11EdgeS005G034082P07LogP1 = N3.frac (47528038892021041842489) (3924416437430852640295225) := by simp only [q11EdgeS005G034082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge10 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (47528038892021041842489 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1 * 3924416437430852640295225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P07LogP0 * (q11EdgeS005G034082P07LogY ^ 2)) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (47528038892021041842489 : Int) * 3924416437430852640295225 = (47528038892021041842489 : Int) * 3924416437430852640295225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P07LogP0 * (q11EdgeS005G034082P07LogY ^ 2)) = q11EdgeS005G034082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P07LogY ^ 2) 0 q11EdgeS005G034082P07LogP0 q11EdgeS005G034082P07LogP1 q11EdgeS005G034082P07LogP0_exact hBridge19
theorem q11EdgeS005G034082P07LogP2_exact : (q11EdgeS005G034082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P07LogP2 := by
  have hBridge1 : q11EdgeS005G034082P07LogP2 = N3.frac (2258914480921464742680353502923511331885715121) (15401044374377465336184493042876016541375157800625) := by simp only [q11EdgeS005G034082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P07LogP1 = N3.frac (47528038892021041842489) (3924416437430852640295225) := by simp only [q11EdgeS005G034082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge10 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge9.trans hBridge8
  have hInt11 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15401044374377465336184493042876016541375157800625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (47528038892021041842489 : Int) * (47528038892021041842489 : Int) * (15401044374377465336184493042876016541375157800625 : Int) = (2258914480921464742680353502923511331885715121 : Int) * 3924416437430852640295225 * 3924416437430852640295225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P07LogP1 * (q11EdgeS005G034082P07LogY ^ 2)) = N3.frac (2258914480921464742680353502923511331885715121) (15401044374377465336184493042876016541375157800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15401044374377465336184493042876016541375157800625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15401044374377465336184493042876016541375157800625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2258914480921464742680353502923511331885715121 : Int) * 15401044374377465336184493042876016541375157800625 = (2258914480921464742680353502923511331885715121 : Int) * 15401044374377465336184493042876016541375157800625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P07LogP1 * (q11EdgeS005G034082P07LogY ^ 2)) = q11EdgeS005G034082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P07LogY ^ 2) 1 q11EdgeS005G034082P07LogP1 q11EdgeS005G034082P07LogP2 q11EdgeS005G034082P07LogP1_exact hBridge19
theorem q11EdgeS005G034082P07LogP3_exact : (q11EdgeS005G034082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P07LogP3 := by
  have hBridge1 : q11EdgeS005G034082P07LogP3 = N3.frac (107361775302984900010422284267951729197150343896580831752925207576169) (60440111696408887239724607984003948626516391734359746825368355861689515625) := by simp only [q11EdgeS005G034082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P07LogP2 = N3.frac (2258914480921464742680353502923511331885715121) (15401044374377465336184493042876016541375157800625) := by simp only [q11EdgeS005G034082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge10 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge9.trans hBridge8
  have hInt11 : (15401044374377465336184493042876016541375157800625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (60440111696408887239724607984003948626516391734359746825368355861689515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2258914480921464742680353502923511331885715121 : Int) * (47528038892021041842489 : Int) * (60440111696408887239724607984003948626516391734359746825368355861689515625 : Int) = (107361775302984900010422284267951729197150343896580831752925207576169 : Int) * 15401044374377465336184493042876016541375157800625 * 3924416437430852640295225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P07LogP2 * (q11EdgeS005G034082P07LogY ^ 2)) = N3.frac (107361775302984900010422284267951729197150343896580831752925207576169) (60440111696408887239724607984003948626516391734359746825368355861689515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60440111696408887239724607984003948626516391734359746825368355861689515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (60440111696408887239724607984003948626516391734359746825368355861689515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (107361775302984900010422284267951729197150343896580831752925207576169 : Int) * 60440111696408887239724607984003948626516391734359746825368355861689515625 = (107361775302984900010422284267951729197150343896580831752925207576169 : Int) * 60440111696408887239724607984003948626516391734359746825368355861689515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P07LogP2 * (q11EdgeS005G034082P07LogY ^ 2)) = q11EdgeS005G034082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P07LogY ^ 2) 2 q11EdgeS005G034082P07LogP2 q11EdgeS005G034082P07LogP3 q11EdgeS005G034082P07LogP2_exact hBridge19
theorem q11EdgeS005G034082P07LogP4_exact : (q11EdgeS005G034082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P07LogP4 := by
  have hBridge1 : q11EdgeS005G034082P07LogP4 = N3.frac (5102694632116690500949346350548254254624755303244290217338661836814734946347563377568044641) (237192167821543772660590890488076503021025378200488855227920521702497565061306103651619787250390625) := by simp only [q11EdgeS005G034082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P07LogP3 = N3.frac (107361775302984900010422284267951729197150343896580831752925207576169) (60440111696408887239724607984003948626516391734359746825368355861689515625) := by simp only [q11EdgeS005G034082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge10 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge9.trans hBridge8
  have hInt11 : (60440111696408887239724607984003948626516391734359746825368355861689515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (237192167821543772660590890488076503021025378200488855227920521702497565061306103651619787250390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (107361775302984900010422284267951729197150343896580831752925207576169 : Int) * (47528038892021041842489 : Int) * (237192167821543772660590890488076503021025378200488855227920521702497565061306103651619787250390625 : Int) = (5102694632116690500949346350548254254624755303244290217338661836814734946347563377568044641 : Int) * 60440111696408887239724607984003948626516391734359746825368355861689515625 * 3924416437430852640295225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P07LogP3 * (q11EdgeS005G034082P07LogY ^ 2)) = N3.frac (5102694632116690500949346350548254254624755303244290217338661836814734946347563377568044641) (237192167821543772660590890488076503021025378200488855227920521702497565061306103651619787250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (237192167821543772660590890488076503021025378200488855227920521702497565061306103651619787250390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (237192167821543772660590890488076503021025378200488855227920521702497565061306103651619787250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5102694632116690500949346350548254254624755303244290217338661836814734946347563377568044641 : Int) * 237192167821543772660590890488076503021025378200488855227920521702497565061306103651619787250390625 = (5102694632116690500949346350548254254624755303244290217338661836814734946347563377568044641 : Int) * 237192167821543772660590890488076503021025378200488855227920521702497565061306103651619787250390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P07LogP3 * (q11EdgeS005G034082P07LogY ^ 2)) = q11EdgeS005G034082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P07LogY ^ 2) 3 q11EdgeS005G034082P07LogP3 q11EdgeS005G034082P07LogP4 q11EdgeS005G034082P07LogP3_exact hBridge19
theorem q11EdgeS005G034082P07LogP5_exact : (q11EdgeS005G034082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P07LogP5 := by
  have hBridge1 : q11EdgeS005G034082P07LogP5 = N3.frac (242521068929349068508165961473024632387385584263397617427498086300808723627818816632704235368279909403215642551449) (930840842228723735907474353835365050379653746297059090200825966543663349049427792378697755011514123484321718503496572265625) := by simp only [q11EdgeS005G034082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P07LogP4 = N3.frac (5102694632116690500949346350548254254624755303244290217338661836814734946347563377568044641) (237192167821543772660590890488076503021025378200488855227920521702497565061306103651619787250390625) := by simp only [q11EdgeS005G034082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge10 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge9.trans hBridge8
  have hInt11 : (237192167821543772660590890488076503021025378200488855227920521702497565061306103651619787250390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (930840842228723735907474353835365050379653746297059090200825966543663349049427792378697755011514123484321718503496572265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5102694632116690500949346350548254254624755303244290217338661836814734946347563377568044641 : Int) * (47528038892021041842489 : Int) * (930840842228723735907474353835365050379653746297059090200825966543663349049427792378697755011514123484321718503496572265625 : Int) = (242521068929349068508165961473024632387385584263397617427498086300808723627818816632704235368279909403215642551449 : Int) * 237192167821543772660590890488076503021025378200488855227920521702497565061306103651619787250390625 * 3924416437430852640295225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P07LogP4 * (q11EdgeS005G034082P07LogY ^ 2)) = N3.frac (242521068929349068508165961473024632387385584263397617427498086300808723627818816632704235368279909403215642551449) (930840842228723735907474353835365050379653746297059090200825966543663349049427792378697755011514123484321718503496572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (930840842228723735907474353835365050379653746297059090200825966543663349049427792378697755011514123484321718503496572265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (930840842228723735907474353835365050379653746297059090200825966543663349049427792378697755011514123484321718503496572265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (242521068929349068508165961473024632387385584263397617427498086300808723627818816632704235368279909403215642551449 : Int) * 930840842228723735907474353835365050379653746297059090200825966543663349049427792378697755011514123484321718503496572265625 = (242521068929349068508165961473024632387385584263397617427498086300808723627818816632704235368279909403215642551449 : Int) * 930840842228723735907474353835365050379653746297059090200825966543663349049427792378697755011514123484321718503496572265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P07LogP4 * (q11EdgeS005G034082P07LogY ^ 2)) = q11EdgeS005G034082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P07LogY ^ 2) 4 q11EdgeS005G034082P07LogP4 q11EdgeS005G034082P07LogP5 q11EdgeS005G034082P07LogP4_exact hBridge19
theorem q11EdgeS005G034082P07LogP6_exact : (q11EdgeS005G034082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P07LogP6 := by
  have hBridge1 : q11EdgeS005G034082P07LogP6 = N3.frac (11526550796208618418432759511449336035353251485808017628648845685714296723745142595884477073914945213145012097808563836495176515936716561) (3653007101874382377296216058440833681620791525767659044220698464579937792974470629037625265481036277973304999114989258304604306814915088047119140625) := by simp only [q11EdgeS005G034082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P07LogP5 = N3.frac (242521068929349068508165961473024632387385584263397617427498086300808723627818816632704235368279909403215642551449) (930840842228723735907474353835365050379653746297059090200825966543663349049427792378697755011514123484321718503496572265625) := by simp only [q11EdgeS005G034082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge10 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge9.trans hBridge8
  have hInt11 : (930840842228723735907474353835365050379653746297059090200825966543663349049427792378697755011514123484321718503496572265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3653007101874382377296216058440833681620791525767659044220698464579937792974470629037625265481036277973304999114989258304604306814915088047119140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (242521068929349068508165961473024632387385584263397617427498086300808723627818816632704235368279909403215642551449 : Int) * (47528038892021041842489 : Int) * (3653007101874382377296216058440833681620791525767659044220698464579937792974470629037625265481036277973304999114989258304604306814915088047119140625 : Int) = (11526550796208618418432759511449336035353251485808017628648845685714296723745142595884477073914945213145012097808563836495176515936716561 : Int) * 930840842228723735907474353835365050379653746297059090200825966543663349049427792378697755011514123484321718503496572265625 * 3924416437430852640295225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P07LogP5 * (q11EdgeS005G034082P07LogY ^ 2)) = N3.frac (11526550796208618418432759511449336035353251485808017628648845685714296723745142595884477073914945213145012097808563836495176515936716561) (3653007101874382377296216058440833681620791525767659044220698464579937792974470629037625265481036277973304999114989258304604306814915088047119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3653007101874382377296216058440833681620791525767659044220698464579937792974470629037625265481036277973304999114989258304604306814915088047119140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3653007101874382377296216058440833681620791525767659044220698464579937792974470629037625265481036277973304999114989258304604306814915088047119140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11526550796208618418432759511449336035353251485808017628648845685714296723745142595884477073914945213145012097808563836495176515936716561 : Int) * 3653007101874382377296216058440833681620791525767659044220698464579937792974470629037625265481036277973304999114989258304604306814915088047119140625 = (11526550796208618418432759511449336035353251485808017628648845685714296723745142595884477073914945213145012097808563836495176515936716561 : Int) * 3653007101874382377296216058440833681620791525767659044220698464579937792974470629037625265481036277973304999114989258304604306814915088047119140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P07LogP5 * (q11EdgeS005G034082P07LogY ^ 2)) = q11EdgeS005G034082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P07LogY ^ 2) 5 q11EdgeS005G034082P07LogP5 q11EdgeS005G034082P07LogP6 q11EdgeS005G034082P07LogP5_exact hBridge19
def q11EdgeS005G034082P07LogPositive : QI := ⟨((64892280067 : Rat) / 137438953472), ((519138240539 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082P07LogPositive_exact : logPos q11EdgeS005G034082P07LogArgument q11EdgeS005G034082P07LogK = q11EdgeS005G034082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082P07LogArgument q11EdgeS005G034082P07LogK q11EdgeS005G034082P07LogDown q11EdgeS005G034082P07LogUp q11EdgeS005G034082P07LogY q11EdgeS005G034082P07LogH0 q11EdgeS005G034082P07LogP6 q11EdgeS005G034082P07LogPositive
    q11EdgeS005G034082P07LogDown_exact q11EdgeS005G034082P07LogUp_exact q11EdgeS005G034082P07LogY_exact q11EdgeS005G034082P07LogH0_exact q11EdgeS005G034082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P07LogDown = N3.frac (881502364459) (1099511627776) := by simp only [q11EdgeS005G034082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P07LogUp = N3.frac (220375591115) (274877906944) := by simp only [q11EdgeS005G034082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P07LogY = N3.frac (-218009263317) (1981013992235) := by simp only [q11EdgeS005G034082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082P07LogH0 = N3.frac (71966213243702880587065283156447725417463695011351114455074673632132370967473692644361657165030851011414247977402038321419068) (71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125) := by simp only [q11EdgeS005G034082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P07LogP6 = N3.frac (11526550796208618418432759511449336035353251485808017628648845685714296723745142595884477073914945213145012097808563836495176515936716561) (3653007101874382377296216058440833681620791525767659044220698464579937792974470629037625265481036277973304999114989258304604306814915088047119140625) := by simp only [q11EdgeS005G034082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (881502364459 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1981013992235 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-218009263317 : Int) * 1 < (0 : Int) * 1981013992235 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G034082P07LogY) = N3.frac (218009263317) (1981013992235) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-218009263317) (1981013992235))
  have hInt18 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-218009263317 : Int) * (71966213243702880587065283156447725417463695011351114455074673632132370967473692644361657165030851011414247977402038321419068 : Int) * (141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375 : Int) = (-15689301132973793986016922859923177076881556436017424415177779490765382854447498301974966552269690522576004559870975637986774276716728556 : Int) * 1981013992235 * 71674744851611727664875525245323108879233338464873549945463599423862077876805940013159727135886587508292772324769236064453125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogH0) = N3.frac (-15689301132973793986016922859923177076881556436017424415177779490765382854447498301974966552269690522576004559870975637986774276716728556) (141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-15689301132973793986016922859923177076881556436017424415177779490765382854447498301974966552269690522576004559870975637986774276716728556 : Int) * (141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375 : Int) = (-31378602265947587972033845719846354153763112872034848830355558981530765708894996603949933104539381045152009119741951275973548553433457112 : Int) * 1 * 141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogH0)) = N3.frac (-31378602265947587972033845719846354153763112872034848830355558981530765708894996603949933104539381045152009119741951275973548553433457112) (141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3653007101874382377296216058440833681620791525767659044220698464579937792974470629037625265481036277973304999114989258304604306814915088047119140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7236658182546977584722506999090992001169257165841647116241950269737637309548310996265577743194489414712762131054068012423145805525389755814760018560213623046875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (218009263317 : Int) * (11526550796208618418432759511449336035353251485808017628648845685714296723745142595884477073914945213145012097808563836495176515936716561 : Int) * (7236658182546977584722506999090992001169257165841647116241950269737637309548310996265577743194489414712762131054068012423145805525389755814760018560213623046875 : Int) = (2512894847667420698048883554790494576036143824281641603713884122024987539678425198585891882919972963034159632136297752088080671463242287655443692837 : Int) * 1981013992235 * 3653007101874382377296216058440833681620791525767659044220698464579937792974470629037625265481036277973304999114989258304604306814915088047119140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G034082P07LogY) * q11EdgeS005G034082P07LogP6) = N3.frac (2512894847667420698048883554790494576036143824281641603713884122024987539678425198585891882919972963034159632136297752088080671463242287655443692837) (7236658182546977584722506999090992001169257165841647116241950269737637309548310996265577743194489414712762131054068012423145805525389755814760018560213623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1981013992235 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-218009263317 : Int) * (-218009263317 : Int) * (3924416437430852640295225 : Int) = (47528038892021041842489 : Int) * 1981013992235 * 1981013992235 := by decide +kernel
  have hBridge37 : (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) = N3.frac (47528038892021041842489) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G034082P07LogY ^ 2) = (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogY) := pow_two q11EdgeS005G034082P07LogY
  have hBridge39 : (q11EdgeS005G034082P07LogY ^ 2) = N3.frac (47528038892021041842489) (3924416437430852640295225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3924416437430852640295225 - (47528038892021041842489 : Int) * 1) * (3924416437430852640295225 : Int) = (3876888398538831598452736 : Int) * 1 * 3924416437430852640295225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G034082P07LogY ^ 2)) = N3.frac (3876888398538831598452736) (3924416437430852640295225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7236658182546977584722506999090992001169257165841647116241950269737637309548310996265577743194489414712762131054068012423145805525389755814760018560213623046875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3924416437430852640295225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7149016063767778765306217338074892503518565878989872382553515750540361188502661839048078598289526731987902915991264494065642566572330964791632435609600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3876888398538831598452736 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2512894847667420698048883554790494576036143824281641603713884122024987539678425198585891882919972963034159632136297752088080671463242287655443692837 : Int) * 3924416437430852640295225 * (7149016063767778765306217338074892503518565878989872382553515750540361188502661839048078598289526731987902915991264494065642566572330964791632435609600000000000 : Int) = (2512894847667420698048883554790494576036143824281641603713884122024987539678425198585891882919972963034159632136297752088080671463242287655443692837 : Int) * 7236658182546977584722506999090992001169257165841647116241950269737637309548310996265577743194489414712762131054068012423145805525389755814760018560213623046875 * (3876888398538831598452736 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G034082P07LogY) * q11EdgeS005G034082P07LogP6) / ((1 : Rat) - (q11EdgeS005G034082P07LogY ^ 2))) = N3.frac (2512894847667420698048883554790494576036143824281641603713884122024987539678425198585891882919972963034159632136297752088080671463242287655443692837) (7149016063767778765306217338074892503518565878989872382553515750540361188502661839048078598289526731987902915991264494065642566572330964791632435609600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7149016063767778765306217338074892503518565878989872382553515750540361188502661839048078598289526731987902915991264494065642566572330964791632435609600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3574508031883889382653108669037446251759282939494936191276757875270180594251330919524039299144763365993951457995632247032821283286165482395816217804800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2512894847667420698048883554790494576036143824281641603713884122024987539678425198585891882919972963034159632136297752088080671463242287655443692837 : Int) * (3574508031883889382653108669037446251759282939494936191276757875270180594251330919524039299144763365993951457995632247032821283286165482395816217804800000000000 : Int) = (2512894847667420698048883554790494576036143824281641603713884122024987539678425198585891882919972963034159632136297752088080671463242287655443692837 : Int) * 1 * 7149016063767778765306217338074892503518565878989872382553515750540361188502661839048078598289526731987902915991264494065642566572330964791632435609600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G034082P07LogY) * q11EdgeS005G034082P07LogP6) / ((1 : Rat) - (q11EdgeS005G034082P07LogY ^ 2)))) = N3.frac (2512894847667420698048883554790494576036143824281641603713884122024987539678425198585891882919972963034159632136297752088080671463242287655443692837) (3574508031883889382653108669037446251759282939494936191276757875270180594251330919524039299144763365993951457995632247032821283286165482395816217804800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G034082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G034082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G034082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G034082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((220375591115 : Int) * 1099511627776 - (881502364459 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G034082P07LogUp - q11EdgeS005G034082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (881502364459 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (881502364459 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (881502364459 : Int) = (1 : Int) * 1099511627776 * (881502364459 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P07LogUp - q11EdgeS005G034082P07LogDown) / q11EdgeS005G034082P07LogDown) = N3.frac (1) (881502364459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3574508031883889382653108669037446251759282939494936191276757875270180594251330919524039299144763365993951457995632247032821283286165482395816217804800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (55047423691011896492857873503176672277092957268222017345662071279160781151470496160670205206829355836306852453132736604305447762606948428895569754193920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-31378602265947587972033845719846354153763112872034848830355558981530765708894996603949933104539381045152009119741951275973548553433457112 : Int) * 3574508031883889382653108669037446251759282939494936191276757875270180594251330919524039299144763365993951457995632247032821283286165482395816217804800000000000 - (2512894847667420698048883554790494576036143824281641603713884122024987539678425198585891882919972963034159632136297752088080671463242287655443692837 : Int) * 141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375) * (55047423691011896492857873503176672277092957268222017345662071279160781151470496160670205206829355836306852453132736604305447762606948428895569754193920000000000 : Int) = (-12165133908760348250757633040878644041617804299763240504747971341345574608592443513936318068474027560721854679553193268281120535002387559160502444850961294375533 : Int) * 141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375 * 3574508031883889382653108669037446251759282939494936191276757875270180594251330919524039299144763365993951457995632247032821283286165482395816217804800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P07LogY) * q11EdgeS005G034082P07LogP6) / ((1 : Rat) - (q11EdgeS005G034082P07LogY ^ 2))))) = N3.frac (-12165133908760348250757633040878644041617804299763240504747971341345574608592443513936318068474027560721854679553193268281120535002387559160502444850961294375533) (55047423691011896492857873503176672277092957268222017345662071279160781151470496160670205206829355836306852453132736604305447762606948428895569754193920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G034082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (55047423691011896492857873503176672277092957268222017345662071279160781151470496160670205206829355836306852453132736604305447762606948428895569754193920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2687862484912690258440325854647298451029929554112403190706155824177772517161645320345224863614714640444670529938121904507101941533542403754666491904000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-12165133908760348250757633040878644041617804299763240504747971341345574608592443513936318068474027560721854679553193268281120535002387559160502444850961294375533 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 55047423691011896492857873503176672277092957268222017345662071279160781151470496160670205206829355836306852453132736604305447762606948428895569754193920000000000) * (2687862484912690258440325854647298451029929554112403190706155824177772517161645320345224863614714640444670529938121904507101941533542403754666491904000000000000000000000 : Int) = (1269083624011390910204640854597962231365930914022391423395259529435175935462757633739483891498732704055748527748607449907360943806430861061795427018258757634896883194343 : Int) * 55047423691011896492857873503176672277092957268222017345662071279160781151470496160670205206829355836306852453132736604305447762606948428895569754193920000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P07LogY) * q11EdgeS005G034082P07LogP6) / ((1 : Rat) - (q11EdgeS005G034082P07LogY ^ 2))))) + ((q11EdgeS005G034082P07LogK : Rat) * L2.lo)) = N3.frac (1269083624011390910204640854597962231365930914022391423395259529435175935462757633739483891498732704055748527748607449907360943806430861061795427018258757634896883194343) (2687862484912690258440325854647298451029929554112403190706155824177772517161645320345224863614714640444670529938121904507101941533542403754666491904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3574508031883889382653108669037446251759282939494936191276757875270180594251330919524039299144763365993951457995632247032821283286165482395816217804800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (275237118455059482464289367515883361385464786341110086728310356395803905757352480803351026034146779181534262265663683021527238813034742144477848770969600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-31378602265947587972033845719846354153763112872034848830355558981530765708894996603949933104539381045152009119741951275973548553433457112 : Int) * 3574508031883889382653108669037446251759282939494936191276757875270180594251330919524039299144763365993951457995632247032821283286165482395816217804800000000000 + (2512894847667420698048883554790494576036143824281641603713884122024987539678425198585891882919972963034159632136297752088080671463242287655443692837 : Int) * 141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375) * (275237118455059482464289367515883361385464786341110086728310356395803905757352480803351026034146779181534262265663683021527238813034742144477848770969600000000000 : Int) = (-60825669543414755447247382416893692140651285334106636374800483899755934888170369488571112861787910453639597561458705758056612821190373372397172911955868143180767 : Int) * 141988672440916361295540658450580059683351612318406137491919511622537860816753807735831479490185951055993746072287026311153424928271484375 * 3574508031883889382653108669037446251759282939494936191276757875270180594251330919524039299144763365993951457995632247032821283286165482395816217804800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P07LogY) * q11EdgeS005G034082P07LogP6) / ((1 : Rat) - (q11EdgeS005G034082P07LogY ^ 2))))) = N3.frac (-60825669543414755447247382416893692140651285334106636374800483899755934888170369488571112861787910453639597561458705758056612821190373372397172911955868143180767) (275237118455059482464289367515883361385464786341110086728310356395803905757352480803351026034146779181534262265663683021527238813034742144477848770969600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (275237118455059482464289367515883361385464786341110086728310356395803905757352480803351026034146779181534262265663683021527238813034742144477848770969600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (881502364459 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (275237118455059482464289367515883361385464786341110086728310356395803905757352480803351026034146779181534262265663683021527238813034742144477848770969600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-60825669543414755447247382416893692140651285334106636374800483899755934888170369488571112861787910453639597561458705758056612821190373372397172911955868143180767 : Int) * 881502364459 + (1 : Int) * 275237118455059482464289367515883361385464786341110086728310356395803905757352480803351026034146779181534262265663683021527238813034742144477848770969600000000000) * (275237118455059482464289367515883361385464786341110086728310356395803905757352480803351026034146779181534262265663683021527238813034742144477848770969600000000000 : Int) = (-60825669543102519054524851977707430473485309071158938050025354248876716319628626380101477045796170031609444134133701058326180191465447686583250520301468143180767 : Int) * 275237118455059482464289367515883361385464786341110086728310356395803905757352480803351026034146779181534262265663683021527238813034742144477848770969600000000000 * 881502364459 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P07LogY) * q11EdgeS005G034082P07LogP6) / ((1 : Rat) - (q11EdgeS005G034082P07LogY ^ 2))))) + ((q11EdgeS005G034082P07LogUp - q11EdgeS005G034082P07LogDown) / q11EdgeS005G034082P07LogDown)) = N3.frac (-60825669543102519054524851977707430473485309071158938050025354248876716319628626380101477045796170031609444134133701058326180191465447686583250520301468143180767) (275237118455059482464289367515883361385464786341110086728310356395803905757352480803351026034146779181534262265663683021527238813034742144477848770969600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G034082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (275237118455059482464289367515883361385464786341110086728310356395803905757352480803351026034146779181534262265663683021527238813034742144477848770969600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2687862484912690258440325854647298451029929554112403190706155824177772517161645320345224863614714640444670529938121904507101941533542403754666491904000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-60825669543102519054524851977707430473485309071158938050025354248876716319628626380101477045796170031609444134133701058326180191465447686583250520301468143180767 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 275237118455059482464289367515883361385464786341110086728310356395803905757352480803351026034146779181534262265663683021527238813034742144477848770969600000000000) * (2687862484912690258440325854647298451029929554112403190706155824177772517161645320345224863614714640444670529938121904507101941533542403754666491904000000000000000000000 : Int) = (1269083624018219251997009510312228337001360619053379195222407647054241041029768391024404957927749503399529585264881005202878099527252675439146881537461619654832194217497 : Int) * 275237118455059482464289367515883361385464786341110086728310356395803905757352480803351026034146779181534262265663683021527238813034742144477848770969600000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P07LogY) * q11EdgeS005G034082P07LogP6) / ((1 : Rat) - (q11EdgeS005G034082P07LogY ^ 2))))) + ((q11EdgeS005G034082P07LogUp - q11EdgeS005G034082P07LogDown) / q11EdgeS005G034082P07LogDown)) + ((q11EdgeS005G034082P07LogK : Rat) * L2.hi)) = N3.frac (1269083624018219251997009510312228337001360619053379195222407647054241041029768391024404957927749503399529585264881005202878099527252675439146881537461619654832194217497) (2687862484912690258440325854647298451029929554112403190706155824177772517161645320345224863614714640444670529938121904507101941533542403754666491904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2687862484912690258440325854647298451029929554112403190706155824177772517161645320345224863614714640444670529938121904507101941533542403754666491904000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (519138240536 : Int) * 2687862484912690258440325854647298451029929554112403190706155824177772517161645320345224863614714640444670529938121904507101941533542403754666491904000000000000000000000 ≤ (1269083624011390910204640854597962231365930914022391423395259529435175935462757633739483891498732704055748527748607449907360943806430861061795427018258757634896883194343 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1269083624011390910204640854597962231365930914022391423395259529435175935462757633739483891498732704055748527748607449907360943806430861061795427018258757634896883194343 : Int) * 1099511627776 < ((519138240536 : Int)+1) * 2687862484912690258440325854647298451029929554112403190706155824177772517161645320345224863614714640444670529938121904507101941533542403754666491904000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P07LogY) * q11EdgeS005G034082P07LogP6) / ((1 : Rat) - (q11EdgeS005G034082P07LogY ^ 2))))) + ((q11EdgeS005G034082P07LogK : Rat) * L2.lo))) = N3.frac (519138240536) 1099511627776 := root129_rdn_cert (519138240536 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2687862484912690258440325854647298451029929554112403190706155824177772517161645320345224863614714640444670529938121904507101941533542403754666491904000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((519138240539 : Int)-1) * 2687862484912690258440325854647298451029929554112403190706155824177772517161645320345224863614714640444670529938121904507101941533542403754666491904000000000000000000000 < (1269083624018219251997009510312228337001360619053379195222407647054241041029768391024404957927749503399529585264881005202878099527252675439146881537461619654832194217497 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1269083624018219251997009510312228337001360619053379195222407647054241041029768391024404957927749503399529585264881005202878099527252675439146881537461619654832194217497 : Int) * 1099511627776 ≤ (519138240539 : Int) * 2687862484912690258440325854647298451029929554112403190706155824177772517161645320345224863614714640444670529938121904507101941533542403754666491904000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P07LogY) * q11EdgeS005G034082P07LogP6) / ((1 : Rat) - (q11EdgeS005G034082P07LogY ^ 2))))) + ((q11EdgeS005G034082P07LogUp - q11EdgeS005G034082P07LogDown) / q11EdgeS005G034082P07LogDown)) + ((q11EdgeS005G034082P07LogK : Rat) * L2.hi))) = N3.frac (519138240539) 1099511627776 := root129_rup_cert (519138240539 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G034082P07LogPositive.lo = N3.frac (64892280067) (137438953472) := by simp only [q11EdgeS005G034082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G034082P07LogPositive.hi = N3.frac (519138240539) (1099511627776) := by simp only [q11EdgeS005G034082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (519138240536 : Int) * 137438953472 = (64892280067 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P07LogY) * q11EdgeS005G034082P07LogP6) / ((1 : Rat) - (q11EdgeS005G034082P07LogY ^ 2))))) + ((q11EdgeS005G034082P07LogK : Rat) * L2.lo))) = q11EdgeS005G034082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (519138240539 : Int) * 1099511627776 = (519138240539 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G034082P07LogY * q11EdgeS005G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P07LogY) * q11EdgeS005G034082P07LogP6) / ((1 : Rat) - (q11EdgeS005G034082P07LogY ^ 2))))) + ((q11EdgeS005G034082P07LogUp - q11EdgeS005G034082P07LogDown) / q11EdgeS005G034082P07LogDown)) + ((q11EdgeS005G034082P07LogK : Rat) * L2.hi))) = q11EdgeS005G034082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G034082P07LogValue : QI := ⟨((64892280067 : Rat) / 137438953472), ((519138240539 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082P07LogValue_exact : logI q11EdgeS005G034082P07LogArgument = q11EdgeS005G034082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082P07LogArgument q11EdgeS005G034082P07LogK q11EdgeS005G034082P07LogPositive q11EdgeS005G034082P07LogValue q11EdgeS005G034082P07LogK_exact q11EdgeS005G034082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P07LogArgument = N3.frac (1909336363913550526458402611450063078680804649) (1190772491431086909832792233932529415687890625) := by simp only [q11EdgeS005G034082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1190772491431086909832792233932529415687890625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1190772491431086909832792233932529415687890625 < (1909336363913550526458402611450063078680804649 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P07LogPositive.lo = N3.frac (64892280067) (137438953472) := by simp only [q11EdgeS005G034082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082P07LogPositive.hi = N3.frac (519138240539) (1099511627776) := by simp only [q11EdgeS005G034082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082P07LogValue.lo = N3.frac (64892280067) (137438953472) := by simp only [q11EdgeS005G034082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082P07LogValue.hi = N3.frac (519138240539) (1099511627776) := by simp only [q11EdgeS005G034082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (64892280067 : Int) * 137438953472 = (64892280067 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P07LogPositive.lo = q11EdgeS005G034082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (519138240539 : Int) * 1099511627776 = (519138240539 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082P07LogPositive.hi = q11EdgeS005G034082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082P07AtanMagnitude : Rat := ((42406180187950464270157 : Rat) / 10538132936181250000000)
def q11EdgeS005G034082P07AtanReduced : Rat := ((10538132936181250000000 : Rat) / 42406180187950464270157)
def q11EdgeS005G034082P07AtanRatio : Rat := ((-253648443225464270157 : Rat) / 180162853687983107080628)
def q11EdgeS005G034082P07AtanDown : Rat := ((-773992549 : Rat) / 549755813888)
def q11EdgeS005G034082P07AtanUp : Rat := ((-1547985097 : Rat) / 1099511627776)
def q11EdgeS005G034082P07AtanIndex : Nat := 1
theorem q11EdgeS005G034082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082P07AtanArgument = q11EdgeS005G034082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082P07AtanArgument = N3.frac (-42406180187950464270157) (10538132936181250000000) := by simp only [q11EdgeS005G034082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (10538132936181250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-42406180187950464270157 : Int) * 1 < (0 : Int) * 10538132936181250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G034082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G034082P07AtanArgument) = N3.frac (42406180187950464270157) (10538132936181250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-42406180187950464270157) (10538132936181250000000))
  have hBridge8 : q11EdgeS005G034082P07AtanMagnitude = N3.frac (42406180187950464270157) (10538132936181250000000) := by simp only [q11EdgeS005G034082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (10538132936181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10538132936181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42406180187950464270157 : Int) * 10538132936181250000000 = (42406180187950464270157 : Int) * 10538132936181250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G034082P07AtanArgument) = q11EdgeS005G034082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G034082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082P07AtanMagnitude = q11EdgeS005G034082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G034082P07AtanMagnitude = N3.frac (42406180187950464270157) (10538132936181250000000) := by simp only [q11EdgeS005G034082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10538132936181250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 10538132936181250000000 < (42406180187950464270157 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (10538132936181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (42406180187950464270157 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (42406180187950464270157 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 10538132936181250000000 * (42406180187950464270157 : Int) = (10538132936181250000000 : Int) * 1 * (42406180187950464270157 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082P07AtanMagnitude) = N3.frac (10538132936181250000000) (42406180187950464270157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082P07AtanReduced = N3.frac (10538132936181250000000) (42406180187950464270157) := by simp only [q11EdgeS005G034082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (42406180187950464270157 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (42406180187950464270157 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (10538132936181250000000 : Int) * 42406180187950464270157 = (10538132936181250000000 : Int) * 42406180187950464270157 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082P07AtanMagnitude) = q11EdgeS005G034082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082P07AtanIndex_exact : atIdx q11EdgeS005G034082P07AtanReduced = q11EdgeS005G034082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G034082P07AtanReduced = N3.frac (10538132936181250000000) (42406180187950464270157) := by simp only [q11EdgeS005G034082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (42406180187950464270157 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 42406180187950464270157 ≤ (10538132936181250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (42406180187950464270157 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (10538132936181250000000 : Int) * 8 < (3 : Int) * 42406180187950464270157 := by decide +kernel
  have hBridge25 : q11EdgeS005G034082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G034082P07AtanIndex]
theorem q11EdgeS005G034082P07AtanRatio_exact : (q11EdgeS005G034082P07AtanReduced - (q11EdgeS005G034082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082P07AtanReduced * ((q11EdgeS005G034082P07AtanIndex : Rat) / 4)) = q11EdgeS005G034082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G034082P07AtanReduced = N3.frac (10538132936181250000000) (42406180187950464270157) := by simp only [q11EdgeS005G034082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G034082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G034082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G034082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (42406180187950464270157 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (169624720751801857080628 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((10538132936181250000000 : Int) * 4 - (1 : Int) * 42406180187950464270157) * (169624720751801857080628 : Int) = (-253648443225464270157 : Int) * 42406180187950464270157 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082P07AtanReduced - ((q11EdgeS005G034082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-253648443225464270157) (169624720751801857080628) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (42406180187950464270157 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42406180187950464270157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10538132936181250000000 : Int) * (1 : Int) * (42406180187950464270157 : Int) = (2634533234045312500000 : Int) * 42406180187950464270157 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P07AtanReduced * ((q11EdgeS005G034082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2634533234045312500000) (42406180187950464270157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (42406180187950464270157 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42406180187950464270157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 42406180187950464270157 + (2634533234045312500000 : Int) * 1) * (42406180187950464270157 : Int) = (45040713421995776770157 : Int) * 1 * 42406180187950464270157 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082P07AtanReduced * ((q11EdgeS005G034082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (45040713421995776770157) (42406180187950464270157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (169624720751801857080628 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (42406180187950464270157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (180162853687983107080628 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45040713421995776770157 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-253648443225464270157 : Int) * 42406180187950464270157 * (180162853687983107080628 : Int) = (-253648443225464270157 : Int) * 169624720751801857080628 * (45040713421995776770157 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082P07AtanReduced - ((q11EdgeS005G034082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P07AtanReduced * ((q11EdgeS005G034082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-253648443225464270157) (180162853687983107080628) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082P07AtanRatio = N3.frac (-253648443225464270157) (180162853687983107080628) := by simp only [q11EdgeS005G034082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (180162853687983107080628 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (180162853687983107080628 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-253648443225464270157 : Int) * 180162853687983107080628 = (-253648443225464270157 : Int) * 180162853687983107080628 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082P07AtanReduced - ((q11EdgeS005G034082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P07AtanReduced * ((q11EdgeS005G034082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082P07AtanDown_exact : rdn q11EdgeS005G034082P07AtanRatio = q11EdgeS005G034082P07AtanDown := by
  have hBridge1 : q11EdgeS005G034082P07AtanRatio = N3.frac (-253648443225464270157) (180162853687983107080628) := by simp only [q11EdgeS005G034082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (180162853687983107080628 : Nat) := by decide +kernel
  have hInt3 : (-1547985098 : Int) * 180162853687983107080628 ≤ (-253648443225464270157 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-253648443225464270157 : Int) * 1099511627776 < ((-1547985098 : Int)+1) * 180162853687983107080628 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082P07AtanRatio) = N3.frac (-1547985098) 1099511627776 := root129_rdn_cert (-1547985098 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1547985098 : Int) * 549755813888 = (-773992549 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082P07AtanRatio) = q11EdgeS005G034082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082P07AtanUp_exact : rup q11EdgeS005G034082P07AtanRatio = q11EdgeS005G034082P07AtanUp := by
  have hBridge1 : q11EdgeS005G034082P07AtanRatio = N3.frac (-253648443225464270157) (180162853687983107080628) := by simp only [q11EdgeS005G034082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (180162853687983107080628 : Nat) := by decide +kernel
  have hInt3 : ((-1547985097 : Int)-1) * 180162853687983107080628 < (-253648443225464270157 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-253648443225464270157 : Int) * 1099511627776 ≤ (-1547985097 : Int) * 180162853687983107080628 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082P07AtanRatio) = N3.frac (-1547985097) 1099511627776 := root129_rup_cert (-1547985097 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P07AtanUp = N3.frac (-1547985097) (1099511627776) := by simp only [q11EdgeS005G034082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1547985097 : Int) * 1099511627776 = (-1547985097 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082P07AtanRatio) = q11EdgeS005G034082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082P07AtanH0 : Rat := ((794343920086487851105412052268063393102554045980942947564007085242822744374772539142445220831154342402721967940106095927 : Rat) / (315 * 2 ^ 390))
def q11EdgeS005G034082P07AtanH1 : Rat := ((876087390786481687677354764693247380126826944733743790408681592113735480730248866477276852280433 : Rat) / (315 * 2 ^ 312))
def q11EdgeS005G034082P07AtanH2 : Rat := ((1739237616956493282396891199788644510019554718583416815260834686536551847 : Rat) / (315 * 2 ^ 234))
def q11EdgeS005G034082P07AtanH3 : Rat := ((822093403607812498833652253007475582717699721549 : Rat) / (63 * 2 ^ 156))
def q11EdgeS005G034082P07AtanH4 : Rat := ((302230964760003369344125 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G034082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P07AtanP1 : Rat := ((599064465907517401 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G034082P07AtanP2 : Rat := ((358878234313059078440098763117794801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G034082P07AtanP3 : Rat := ((214991197764585621818367195299737038128822259654832201 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G034082P07AtanP4 : Rat := ((128793587063658934514506224380360974529404280886319817429737941142629601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G034082P07AtanP5 : Rat := ((77155661446604181944881683848624789261324229344625078315670571969441167073078650805187001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G034082P07AtanP6 : Rat := ((46221215116251165672031332897425701343380590818484797599922376705576084147500177212098284226329329466504401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G034082P07AtanH6_exact : hsum (-q11EdgeS005G034082P07AtanDown ^ 2) 6 0 = q11EdgeS005G034082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-773992549 : Int) * (-773992549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07AtanDown ^ 2) = (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) := pow_two q11EdgeS005G034082P07AtanDown
  have hBridge8 : (q11EdgeS005G034082P07AtanDown ^ 2) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P07AtanDown ^ 2)) = N3.frac (-599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082P07AtanH5_exact : hsum (-q11EdgeS005G034082P07AtanDown ^ 2) 5 1 = q11EdgeS005G034082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-773992549 : Int) * (-773992549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07AtanDown ^ 2) = (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) := pow_two q11EdgeS005G034082P07AtanDown
  have hBridge8 : (q11EdgeS005G034082P07AtanDown ^ 2) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P07AtanDown ^ 2)) = N3.frac (-599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-599064465907517401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH6)) = q11EdgeS005G034082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P07AtanDown ^ 2) 5 0 q11EdgeS005G034082P07AtanH6 q11EdgeS005G034082P07AtanH5 q11EdgeS005G034082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_585df076a62c1acb : q11EdgeS005G034082P07AtanH4 = N3.frac (302230964760003369344125) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanH4_exact : hsum (-q11EdgeS005G034082P07AtanDown ^ 2) 4 2 = q11EdgeS005G034082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-773992549 : Int) * (-773992549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07AtanDown ^ 2) = (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) := pow_two q11EdgeS005G034082P07AtanDown
  have hBridge8 : (q11EdgeS005G034082P07AtanDown ^ 2) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P07AtanDown ^ 2)) = N3.frac (-599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P07AtanH4 = N3.frac (302230964760003369344125) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_585df076a62c1acb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-599064465907517401 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-54460405991592491 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH5) = N3.frac (-54460405991592491) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-54460405991592491 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302230964760003369344125 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH5)) = N3.frac (302230964760003369344125) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302230964760003369344125 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302230964760003369344125 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH5)) = q11EdgeS005G034082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P07AtanDown ^ 2) 4 1 q11EdgeS005G034082P07AtanH5 q11EdgeS005G034082P07AtanH4 q11EdgeS005G034082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b9c48b9525ee3d56 : q11EdgeS005G034082P07AtanH3 = N3.frac (822093403607812498833652253007475582717699721549) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanH3_exact : hsum (-q11EdgeS005G034082P07AtanDown ^ 2) 3 3 = q11EdgeS005G034082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-773992549 : Int) * (-773992549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07AtanDown ^ 2) = (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) := pow_two q11EdgeS005G034082P07AtanDown
  have hBridge8 : (q11EdgeS005G034082P07AtanDown ^ 2) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P07AtanDown ^ 2)) = N3.frac (-599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P07AtanH3 = N3.frac (822093403607812498833652253007475582717699721549) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b9c48b9525ee3d56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P07AtanH4 = N3.frac (302230964760003369344125) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_585df076a62c1acb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-599064465907517401 : Int) * (302230964760003369344125 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-181055831484665131495056490516548394619125 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH4) = N3.frac (-181055831484665131495056490516548394619125) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-181055831484665131495056490516548394619125 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (822093403607812498833652253007475582717699721549 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH4)) = N3.frac (822093403607812498833652253007475582717699721549) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (822093403607812498833652253007475582717699721549 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (822093403607812498833652253007475582717699721549 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH4)) = q11EdgeS005G034082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P07AtanDown ^ 2) 3 2 q11EdgeS005G034082P07AtanH4 q11EdgeS005G034082P07AtanH3 q11EdgeS005G034082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_faceee5dfa6ee478 : q11EdgeS005G034082P07AtanH2 = N3.frac (1739237616956493282396891199788644510019554718583416815260834686536551847) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanH2_exact : hsum (-q11EdgeS005G034082P07AtanDown ^ 2) 2 4 = q11EdgeS005G034082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-773992549 : Int) * (-773992549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07AtanDown ^ 2) = (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) := pow_two q11EdgeS005G034082P07AtanDown
  have hBridge8 : (q11EdgeS005G034082P07AtanDown ^ 2) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P07AtanDown ^ 2)) = N3.frac (-599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P07AtanH2 = N3.frac (1739237616956493282396891199788644510019554718583416815260834686536551847) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_faceee5dfa6ee478
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P07AtanH3 = N3.frac (822093403607812498833652253007475582717699721549) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b9c48b9525ee3d56
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-599064465907517401 : Int) * (822093403607812498833652253007475582717699721549 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-492486945758407333455501033180799624948480704119328024283572174149 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH3) = N3.frac (-492486945758407333455501033180799624948480704119328024283572174149) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-492486945758407333455501033180799624948480704119328024283572174149 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1739237616956493282396891199788644510019554718583416815260834686536551847 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH3)) = N3.frac (1739237616956493282396891199788644510019554718583416815260834686536551847) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1739237616956493282396891199788644510019554718583416815260834686536551847 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1739237616956493282396891199788644510019554718583416815260834686536551847 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH3)) = q11EdgeS005G034082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P07AtanDown ^ 2) 2 3 q11EdgeS005G034082P07AtanH3 q11EdgeS005G034082P07AtanH2 q11EdgeS005G034082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_069c1dcdfbd2292c : q11EdgeS005G034082P07AtanH1 = N3.frac (876087390786481687677354764693247380126826944733743790408681592113735480730248866477276852280433) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanH1_exact : hsum (-q11EdgeS005G034082P07AtanDown ^ 2) 1 5 = q11EdgeS005G034082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-773992549 : Int) * (-773992549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07AtanDown ^ 2) = (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) := pow_two q11EdgeS005G034082P07AtanDown
  have hBridge8 : (q11EdgeS005G034082P07AtanDown ^ 2) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P07AtanDown ^ 2)) = N3.frac (-599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P07AtanH1 = N3.frac (876087390786481687677354764693247380126826944733743790408681592113735480730248866477276852280433) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_069c1dcdfbd2292c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P07AtanH2 = N3.frac (1739237616956493282396891199788644510019554718583416815260834686536551847) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_faceee5dfa6ee478
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-599064465907517401 : Int) * (1739237616956493282396891199788644510019554718583416815260834686536551847 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-1041915454088304978356977857979378188582014102072264909692344596828671966984118078691189647 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH2) = N3.frac (-1041915454088304978356977857979378188582014102072264909692344596828671966984118078691189647) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-1041915454088304978356977857979378188582014102072264909692344596828671966984118078691189647 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (876087390786481687677354764693247380126826944733743790408681592113735480730248866477276852280433 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH2)) = N3.frac (876087390786481687677354764693247380126826944733743790408681592113735480730248866477276852280433) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (876087390786481687677354764693247380126826944733743790408681592113735480730248866477276852280433 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (876087390786481687677354764693247380126826944733743790408681592113735480730248866477276852280433 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH2)) = q11EdgeS005G034082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P07AtanDown ^ 2) 1 4 q11EdgeS005G034082P07AtanH2 q11EdgeS005G034082P07AtanH1 q11EdgeS005G034082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_245f407bc8d1b7d0 : q11EdgeS005G034082P07AtanH0 = N3.frac (794343920086487851105412052268063393102554045980942947564007085242822744374772539142445220831154342402721967940106095927) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanH0_exact : hsum (-q11EdgeS005G034082P07AtanDown ^ 2) 0 6 = q11EdgeS005G034082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-773992549 : Int) * (-773992549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P07AtanDown ^ 2) = (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) := pow_two q11EdgeS005G034082P07AtanDown
  have hBridge8 : (q11EdgeS005G034082P07AtanDown ^ 2) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P07AtanDown ^ 2)) = N3.frac (-599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P07AtanH0 = N3.frac (794343920086487851105412052268063393102554045980942947564007085242822744374772539142445220831154342402721967940106095927) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_245f407bc8d1b7d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P07AtanH1 = N3.frac (876087390786481687677354764693247380126826944733743790408681592113735480730248866477276852280433) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_069c1dcdfbd2292c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-599064465907517401 : Int) * (876087390786481687677354764693247380126826944733743790408681592113735480730248866477276852280433 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-524832824849814133396150831861207853497711640457261830509786771006538611226783666386867325556915939652344479314633 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH1) = N3.frac (-524832824849814133396150831861207853497711640457261830509786771006538611226783666386867325556915939652344479314633) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-524832824849814133396150831861207853497711640457261830509786771006538611226783666386867325556915939652344479314633 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794343920086487851105412052268063393102554045980942947564007085242822744374772539142445220831154342402721967940106095927 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH1)) = N3.frac (794343920086487851105412052268063393102554045980942947564007085242822744374772539142445220831154342402721967940106095927) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794343920086487851105412052268063393102554045980942947564007085242822744374772539142445220831154342402721967940106095927 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794343920086487851105412052268063393102554045980942947564007085242822744374772539142445220831154342402721967940106095927 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P07AtanDown ^ 2)) * q11EdgeS005G034082P07AtanH1)) = q11EdgeS005G034082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P07AtanDown ^ 2) 0 5 q11EdgeS005G034082P07AtanH1 q11EdgeS005G034082P07AtanH0 q11EdgeS005G034082P07AtanH1_exact hBridge33
theorem q11EdgeS005G034082P07AtanP0_exact : (q11EdgeS005G034082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G034082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5a1f24cfd5b14559 : q11EdgeS005G034082P07AtanP1 = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanP1_exact : (q11EdgeS005G034082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G034082P07AtanP1 = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5a1f24cfd5b14559
  have hBridge2 : q11EdgeS005G034082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-773992549 : Int) * (-773992549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P07AtanDown ^ 2) = (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) := pow_two q11EdgeS005G034082P07AtanDown
  have hBridge10 : (q11EdgeS005G034082P07AtanDown ^ 2) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (599064465907517401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P07AtanP0 * (q11EdgeS005G034082P07AtanDown ^ 2)) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (599064465907517401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (599064465907517401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P07AtanP0 * (q11EdgeS005G034082P07AtanDown ^ 2)) = q11EdgeS005G034082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P07AtanDown ^ 2) 0 q11EdgeS005G034082P07AtanP0 q11EdgeS005G034082P07AtanP1 q11EdgeS005G034082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_687c0fcbe224a750 : q11EdgeS005G034082P07AtanP2 = N3.frac (358878234313059078440098763117794801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanP2_exact : (q11EdgeS005G034082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G034082P07AtanP2 = N3.frac (358878234313059078440098763117794801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_687c0fcbe224a750
  have hBridge2 : q11EdgeS005G034082P07AtanP1 = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5a1f24cfd5b14559
  have hBridge3 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-773992549 : Int) * (-773992549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P07AtanDown ^ 2) = (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) := pow_two q11EdgeS005G034082P07AtanDown
  have hBridge10 : (q11EdgeS005G034082P07AtanDown ^ 2) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (599064465907517401 : Int) * (599064465907517401 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (358878234313059078440098763117794801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P07AtanP1 * (q11EdgeS005G034082P07AtanDown ^ 2)) = N3.frac (358878234313059078440098763117794801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358878234313059078440098763117794801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (358878234313059078440098763117794801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P07AtanP1 * (q11EdgeS005G034082P07AtanDown ^ 2)) = q11EdgeS005G034082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P07AtanDown ^ 2) 1 q11EdgeS005G034082P07AtanP1 q11EdgeS005G034082P07AtanP2 q11EdgeS005G034082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a95f085662a6dde : q11EdgeS005G034082P07AtanP3 = N3.frac (214991197764585621818367195299737038128822259654832201) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanP3_exact : (q11EdgeS005G034082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G034082P07AtanP3 = N3.frac (214991197764585621818367195299737038128822259654832201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a95f085662a6dde
  have hBridge2 : q11EdgeS005G034082P07AtanP2 = N3.frac (358878234313059078440098763117794801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_687c0fcbe224a750
  have hBridge3 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-773992549 : Int) * (-773992549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P07AtanDown ^ 2) = (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) := pow_two q11EdgeS005G034082P07AtanDown
  have hBridge10 : (q11EdgeS005G034082P07AtanDown ^ 2) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358878234313059078440098763117794801 : Int) * (599064465907517401 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (214991197764585621818367195299737038128822259654832201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P07AtanP2 * (q11EdgeS005G034082P07AtanDown ^ 2)) = N3.frac (214991197764585621818367195299737038128822259654832201) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214991197764585621818367195299737038128822259654832201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (214991197764585621818367195299737038128822259654832201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P07AtanP2 * (q11EdgeS005G034082P07AtanDown ^ 2)) = q11EdgeS005G034082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P07AtanDown ^ 2) 2 q11EdgeS005G034082P07AtanP2 q11EdgeS005G034082P07AtanP3 q11EdgeS005G034082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e94c5c1c18093c7f : q11EdgeS005G034082P07AtanP4 = N3.frac (128793587063658934514506224380360974529404280886319817429737941142629601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanP4_exact : (q11EdgeS005G034082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G034082P07AtanP4 = N3.frac (128793587063658934514506224380360974529404280886319817429737941142629601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e94c5c1c18093c7f
  have hBridge2 : q11EdgeS005G034082P07AtanP3 = N3.frac (214991197764585621818367195299737038128822259654832201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a95f085662a6dde
  have hBridge3 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-773992549 : Int) * (-773992549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P07AtanDown ^ 2) = (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) := pow_two q11EdgeS005G034082P07AtanDown
  have hBridge10 : (q11EdgeS005G034082P07AtanDown ^ 2) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214991197764585621818367195299737038128822259654832201 : Int) * (599064465907517401 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (128793587063658934514506224380360974529404280886319817429737941142629601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P07AtanP3 * (q11EdgeS005G034082P07AtanDown ^ 2)) = N3.frac (128793587063658934514506224380360974529404280886319817429737941142629601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128793587063658934514506224380360974529404280886319817429737941142629601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (128793587063658934514506224380360974529404280886319817429737941142629601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P07AtanP3 * (q11EdgeS005G034082P07AtanDown ^ 2)) = q11EdgeS005G034082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P07AtanDown ^ 2) 3 q11EdgeS005G034082P07AtanP3 q11EdgeS005G034082P07AtanP4 q11EdgeS005G034082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c8431c243b865b13 : q11EdgeS005G034082P07AtanP5 = N3.frac (77155661446604181944881683848624789261324229344625078315670571969441167073078650805187001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanP5_exact : (q11EdgeS005G034082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G034082P07AtanP5 = N3.frac (77155661446604181944881683848624789261324229344625078315670571969441167073078650805187001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c8431c243b865b13
  have hBridge2 : q11EdgeS005G034082P07AtanP4 = N3.frac (128793587063658934514506224380360974529404280886319817429737941142629601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e94c5c1c18093c7f
  have hBridge3 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-773992549 : Int) * (-773992549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P07AtanDown ^ 2) = (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) := pow_two q11EdgeS005G034082P07AtanDown
  have hBridge10 : (q11EdgeS005G034082P07AtanDown ^ 2) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128793587063658934514506224380360974529404280886319817429737941142629601 : Int) * (599064465907517401 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (77155661446604181944881683848624789261324229344625078315670571969441167073078650805187001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P07AtanP4 * (q11EdgeS005G034082P07AtanDown ^ 2)) = N3.frac (77155661446604181944881683848624789261324229344625078315670571969441167073078650805187001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77155661446604181944881683848624789261324229344625078315670571969441167073078650805187001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (77155661446604181944881683848624789261324229344625078315670571969441167073078650805187001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P07AtanP4 * (q11EdgeS005G034082P07AtanDown ^ 2)) = q11EdgeS005G034082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P07AtanDown ^ 2) 4 q11EdgeS005G034082P07AtanP4 q11EdgeS005G034082P07AtanP5 q11EdgeS005G034082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fc9f5ab4f996067f : q11EdgeS005G034082P07AtanP6 = N3.frac (46221215116251165672031332897425701343380590818484797599922376705576084147500177212098284226329329466504401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanP6_exact : (q11EdgeS005G034082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G034082P07AtanP6 = N3.frac (46221215116251165672031332897425701343380590818484797599922376705576084147500177212098284226329329466504401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fc9f5ab4f996067f
  have hBridge2 : q11EdgeS005G034082P07AtanP5 = N3.frac (77155661446604181944881683848624789261324229344625078315670571969441167073078650805187001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c8431c243b865b13
  have hBridge3 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-773992549 : Int) * (-773992549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (599064465907517401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P07AtanDown ^ 2) = (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanDown) := pow_two q11EdgeS005G034082P07AtanDown
  have hBridge10 : (q11EdgeS005G034082P07AtanDown ^ 2) = N3.frac (599064465907517401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77155661446604181944881683848624789261324229344625078315670571969441167073078650805187001 : Int) * (599064465907517401 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (46221215116251165672031332897425701343380590818484797599922376705576084147500177212098284226329329466504401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P07AtanP5 * (q11EdgeS005G034082P07AtanDown ^ 2)) = N3.frac (46221215116251165672031332897425701343380590818484797599922376705576084147500177212098284226329329466504401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46221215116251165672031332897425701343380590818484797599922376705576084147500177212098284226329329466504401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (46221215116251165672031332897425701343380590818484797599922376705576084147500177212098284226329329466504401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P07AtanP5 * (q11EdgeS005G034082P07AtanDown ^ 2)) = q11EdgeS005G034082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P07AtanDown ^ 2) 5 q11EdgeS005G034082P07AtanP5 q11EdgeS005G034082P07AtanP6 q11EdgeS005G034082P07AtanP5_exact hBridge19
def q11EdgeS005G034082P07AtanSeries : QI := ⟨((-2415618626718820390554691882620296281937733514328714008661360703147041251288495702534376260869522138120301227681520712458644773054693488350282506209702391 : Rat) / (4095 * 2 ^ 507)), ((-2415618625158327188217779262074929968383568400981842382338984665326624937257561160358801616348602323095306653633710860802360640165093622338309613361188361 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS005G034082P07AtanShifted : QI := ⟨((39855382455601197536914017735100807165854135221084473970213653971627990002358377131984255727105805860713200034848246747223776799132443596945388322924612265251542760846777 : Rat) / (390529632568359375 * 2 ^ 507)), ((39855382455750017766040802389967507315268807322708503165004887628275508350493567957368215843107685385363795154060864783272732874952813664508669909307544604466408003045959 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G034082P07AtanPositive : QI := ⟨((217173348217861675792785642787871165191494252135875553984850651330715715395341633265649872177354487815615839367399685358886238354847125249366327560270479899966796450657721 : Rat) / (390529632568359375 * 2 ^ 507)), ((217173348218010496022730575302804680584909413239483776205052477588592869382693991947012449718666251513987564310103183370736761872775793564658048152119440112994734222182983 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G034082P07AtanValue : QI := ⟨((-729649960795 : Rat) / 549755813888), ((-364824980397 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d455d9d0b37c5a1d : q11EdgeS005G034082P07AtanSeries.lo = N3.frac (-2415618626718820390554691882620296281937733514328714008661360703147041251288495702534376260869522138120301227681520712458644773054693488350282506209702391) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59ddca46ebcfe396 : q11EdgeS005G034082P07AtanSeries.hi = N3.frac (-2415618625158327188217779262074929968383568400981842382338984665326624937257561160358801616348602323095306653633710860802360640165093622338309613361188361) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanSeries_exact : atser q11EdgeS005G034082P07AtanRatio = q11EdgeS005G034082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082P07AtanRatio q11EdgeS005G034082P07AtanDown q11EdgeS005G034082P07AtanUp q11EdgeS005G034082P07AtanH0 q11EdgeS005G034082P07AtanP6 q11EdgeS005G034082P07AtanSeries
    q11EdgeS005G034082P07AtanDown_exact q11EdgeS005G034082P07AtanUp_exact q11EdgeS005G034082P07AtanH0_exact q11EdgeS005G034082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P07AtanDown = N3.frac (-773992549) (549755813888) := by simp only [q11EdgeS005G034082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P07AtanUp = N3.frac (-1547985097) (1099511627776) := by simp only [q11EdgeS005G034082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P07AtanH0 = N3.frac (794343920086487851105412052268063393102554045980942947564007085242822744374772539142445220831154342402721967940106095927) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_245f407bc8d1b7d0
  have hBridge7 : q11EdgeS005G034082P07AtanP6 = N3.frac (46221215116251165672031332897425701343380590818484797599922376705576084147500177212098284226329329466504401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fc9f5ab4f996067f
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-773992549 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G034082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-773992549 : Int) * (794343920086487851105412052268063393102554045980942947564007085242822744374772539142445220831154342402721967940106095927 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (-614816275490393032334610342030279616921034824459053237408639184561152659873805608866063450563973048088701560504258996516977247923 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanH0) = N3.frac (-614816275490393032334610342030279616921034824459053237408639184561152659873805608866063450563973048088701560504258996516977247923) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G034082P07AtanDown) = N3.frac (773992549) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-773992549) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (773992549 : Int) * (46221215116251165672031332897425701343380590818484797599922376705576084147500177212098284226329329466504401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (35774876105704571042716829357146074120875867764725044812113002548487055882762154138343664646863130627240551449708149 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G034082P07AtanDown) * q11EdgeS005G034082P07AtanP6) = N3.frac (35774876105704571042716829357146074120875867764725044812113002548487055882762154138343664646863130627240551449708149) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (35774876105704571042716829357146074120875867764725044812113002548487055882762154138343664646863130627240551449708149 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (35774876105704571042716829357146074120875867764725044812113002548487055882762154138343664646863130627240551449708149 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G034082P07AtanDown) * q11EdgeS005G034082P07AtanP6) / (13 : Rat)) = N3.frac (35774876105704571042716829357146074120875867764725044812113002548487055882762154138343664646863130627240551449708149) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-614816275490393032334610342030279616921034824459053237408639184561152659873805608866063450563973048088701560504258996516977247923 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (35774876105704571042716829357146074120875867764725044812113002548487055882762154138343664646863130627240551449708149 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-2415618626718820390554691882620296281937733514328714008661360703147041251288495702534376260869522138120301227681520712458644773054693488350282506209702391 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanH0) - (((-q11EdgeS005G034082P07AtanDown) * q11EdgeS005G034082P07AtanP6) / (13 : Rat))) = N3.frac (-2415618626718820390554691882620296281937733514328714008661360703147041251288495702534376260869522138120301227681520712458644773054693488350282506209702391) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-614816275490393032334610342030279616921034824459053237408639184561152659873805608866063450563973048088701560504258996516977247923 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (35774876105704571042716829357146074120875867764725044812113002548487055882762154138343664646863130627240551449708149 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-2415618626718820390554691882620296259399561567734834251749758208145014555136699010757598029238330532573456021541363605302136045530921193188735092893568521 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanH0) + (((-q11EdgeS005G034082P07AtanDown) * q11EdgeS005G034082P07AtanP6) / (13 : Rat))) = N3.frac (-2415618626718820390554691882620296259399561567734834251749758208145014555136699010757598029238330532573456021541363605302136045530921193188735092893568521) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-1547985097 : Int) * 549755813888 - (-773992549 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G034082P07AtanUp - q11EdgeS005G034082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-2415618626718820390554691882620296259399561567734834251749758208145014555136699010757598029238330532573456021541363605302136045530921193188735092893568521 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-2415618625158327188217779262074929968383568400981842382338984665326624937257561160358801616348602323095306653633710860802360640165093622338309613361188361 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanH0) + (((-q11EdgeS005G034082P07AtanDown) * q11EdgeS005G034082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P07AtanUp - q11EdgeS005G034082P07AtanDown)) = N3.frac (-2415618625158327188217779262074929968383568400981842382338984665326624937257561160358801616348602323095306653633710860802360640165093622338309613361188361) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G034082P07AtanSeries.lo = N3.frac (-2415618626718820390554691882620296281937733514328714008661360703147041251288495702534376260869522138120301227681520712458644773054693488350282506209702391) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d455d9d0b37c5a1d
  have hBridge53 : q11EdgeS005G034082P07AtanSeries.hi = N3.frac (-2415618625158327188217779262074929968383568400981842382338984665326624937257561160358801616348602323095306653633710860802360640165093622338309613361188361) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59ddca46ebcfe396
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-2415618626718820390554691882620296281937733514328714008661360703147041251288495702534376260869522138120301227681520712458644773054693488350282506209702391 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-2415618626718820390554691882620296281937733514328714008661360703147041251288495702534376260869522138120301227681520712458644773054693488350282506209702391 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanH0) - (((-q11EdgeS005G034082P07AtanDown) * q11EdgeS005G034082P07AtanP6) / (13 : Rat))) = q11EdgeS005G034082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-2415618625158327188217779262074929968383568400981842382338984665326624937257561160358801616348602323095306653633710860802360640165093622338309613361188361 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-2415618625158327188217779262074929968383568400981842382338984665326624937257561160358801616348602323095306653633710860802360640165093622338309613361188361 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G034082P07AtanDown * q11EdgeS005G034082P07AtanH0) + (((-q11EdgeS005G034082P07AtanDown) * q11EdgeS005G034082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P07AtanUp - q11EdgeS005G034082P07AtanDown)) = q11EdgeS005G034082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fa877b7d6e7d9196 : q11EdgeS005G034082P07AtanShifted.lo = N3.frac (39855382455601197536914017735100807165854135221084473970213653971627990002358377131984255727105805860713200034848246747223776799132443596945388322924612265251542760846777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93f4d6a37d88874f : q11EdgeS005G034082P07AtanShifted.hi = N3.frac (39855382455750017766040802389967507315268807322708503165004887628275508350493567957368215843107685385363795154060864783272732874952813664508669909307544604466408003045959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanShifted_exact : atanS q11EdgeS005G034082P07AtanReduced = q11EdgeS005G034082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082P07AtanReduced q11EdgeS005G034082P07AtanRatio q11EdgeS005G034082P07AtanIndex q11EdgeS005G034082P07AtanSeries q11EdgeS005G034082P07AtanShifted
    q11EdgeS005G034082P07AtanIndex_exact q11EdgeS005G034082P07AtanRatio_exact q11EdgeS005G034082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P07AtanSeries.lo = N3.frac (-2415618626718820390554691882620296281937733514328714008661360703147041251288495702534376260869522138120301227681520712458644773054693488350282506209702391) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d455d9d0b37c5a1d
  have hBridge9 : q11EdgeS005G034082P07AtanSeries.hi = N3.frac (-2415618625158327188217779262074929968383568400981842382338984665326624937257561160358801616348602323095306653633710860802360640165093622338309613361188361) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59ddca46ebcfe396
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-2415618626718820390554691882620296281937733514328714008661360703147041251288495702534376260869522138120301227681520712458644773054693488350282506209702391 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (39855382455601197536914017735100807165854135221084473970213653971627990002358377131984255727105805860713200034848246747223776799132443596945388322924612265251542760846777 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G034082P07AtanSeries.lo) = N3.frac (39855382455601197536914017735100807165854135221084473970213653971627990002358377131984255727105805860713200034848246747223776799132443596945388322924612265251542760846777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-2415618625158327188217779262074929968383568400981842382338984665326624937257561160358801616348602323095306653633710860802360640165093622338309613361188361 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (39855382455750017766040802389967507315268807322708503165004887628275508350493567957368215843107685385363795154060864783272732874952813664508669909307544604466408003045959 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G034082P07AtanSeries.hi) = N3.frac (39855382455750017766040802389967507315268807322708503165004887628275508350493567957368215843107685385363795154060864783272732874952813664508669909307544604466408003045959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082P07AtanShifted.lo = N3.frac (39855382455601197536914017735100807165854135221084473970213653971627990002358377131984255727105805860713200034848246747223776799132443596945388322924612265251542760846777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa877b7d6e7d9196
  have hBridge21 : q11EdgeS005G034082P07AtanShifted.hi = N3.frac (39855382455750017766040802389967507315268807322708503165004887628275508350493567957368215843107685385363795154060864783272732874952813664508669909307544604466408003045959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93f4d6a37d88874f
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (39855382455601197536914017735100807165854135221084473970213653971627990002358377131984255727105805860713200034848246747223776799132443596945388322924612265251542760846777 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (39855382455601197536914017735100807165854135221084473970213653971627990002358377131984255727105805860713200034848246747223776799132443596945388322924612265251542760846777 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G034082P07AtanSeries.lo) = q11EdgeS005G034082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (39855382455750017766040802389967507315268807322708503165004887628275508350493567957368215843107685385363795154060864783272732874952813664508669909307544604466408003045959 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (39855382455750017766040802389967507315268807322708503165004887628275508350493567957368215843107685385363795154060864783272732874952813664508669909307544604466408003045959 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G034082P07AtanSeries.hi) = q11EdgeS005G034082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_641072187e23cedb : q11EdgeS005G034082P07AtanPositive.lo = N3.frac (217173348217861675792785642787871165191494252135875553984850651330715715395341633265649872177354487815615839367399685358886238354847125249366327560270479899966796450657721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_055f71858bc1c569 : q11EdgeS005G034082P07AtanPositive.hi = N3.frac (217173348218010496022730575302804680584909413239483776205052477588592869382693991947012449718666251513987564310103183370736761872775793564658048152119440112994734222182983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P07AtanPositive_exact : atanP q11EdgeS005G034082P07AtanMagnitude = q11EdgeS005G034082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082P07AtanMagnitude q11EdgeS005G034082P07AtanReduced q11EdgeS005G034082P07AtanShifted q11EdgeS005G034082P07AtanPositive
    q11EdgeS005G034082P07AtanReduced_exact q11EdgeS005G034082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P07AtanMagnitude = N3.frac (42406180187950464270157) (10538132936181250000000) := by simp only [q11EdgeS005G034082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10538132936181250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 10538132936181250000000 < (42406180187950464270157 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082P07AtanShifted.lo = N3.frac (39855382455601197536914017735100807165854135221084473970213653971627990002358377131984255727105805860713200034848246747223776799132443596945388322924612265251542760846777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa877b7d6e7d9196
  have hBridge24 : q11EdgeS005G034082P07AtanShifted.hi = N3.frac (39855382455750017766040802389967507315268807322708503165004887628275508350493567957368215843107685385363795154060864783272732874952813664508669909307544604466408003045959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93f4d6a37d88874f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (39855382455750017766040802389967507315268807322708503165004887628275508350493567957368215843107685385363795154060864783272732874952813664508669909307544604466408003045959 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (217173348217861675792785642787871165191494252135875553984850651330715715395341633265649872177354487815615839367399685358886238354847125249366327560270479899966796450657721 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P07AtanShifted.hi) = N3.frac (217173348217861675792785642787871165191494252135875553984850651330715715395341633265649872177354487815615839367399685358886238354847125249366327560270479899966796450657721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (39855382455601197536914017735100807165854135221084473970213653971627990002358377131984255727105805860713200034848246747223776799132443596945388322924612265251542760846777 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (217173348218010496022730575302804680584909413239483776205052477588592869382693991947012449718666251513987564310103183370736761872775793564658048152119440112994734222182983 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P07AtanShifted.lo) = N3.frac (217173348218010496022730575302804680584909413239483776205052477588592869382693991947012449718666251513987564310103183370736761872775793564658048152119440112994734222182983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082P07AtanPositive.lo = N3.frac (217173348217861675792785642787871165191494252135875553984850651330715715395341633265649872177354487815615839367399685358886238354847125249366327560270479899966796450657721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_641072187e23cedb
  have hBridge46 : q11EdgeS005G034082P07AtanPositive.hi = N3.frac (217173348218010496022730575302804680584909413239483776205052477588592869382693991947012449718666251513987564310103183370736761872775793564658048152119440112994734222182983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_055f71858bc1c569
  have hInt47 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (217173348217861675792785642787871165191494252135875553984850651330715715395341633265649872177354487815615839367399685358886238354847125249366327560270479899966796450657721 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (217173348217861675792785642787871165191494252135875553984850651330715715395341633265649872177354487815615839367399685358886238354847125249366327560270479899966796450657721 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P07AtanShifted.hi) = q11EdgeS005G034082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (217173348218010496022730575302804680584909413239483776205052477588592869382693991947012449718666251513987564310103183370736761872775793564658048152119440112994734222182983 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (217173348218010496022730575302804680584909413239483776205052477588592869382693991947012449718666251513987564310103183370736761872775793564658048152119440112994734222182983 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P07AtanShifted.lo) = q11EdgeS005G034082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082P07AtanValue_exact : atanI q11EdgeS005G034082P07AtanArgument = q11EdgeS005G034082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082P07AtanArgument q11EdgeS005G034082P07AtanMagnitude q11EdgeS005G034082P07AtanPositive q11EdgeS005G034082P07AtanValue
    q11EdgeS005G034082P07AtanMagnitude_exact q11EdgeS005G034082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P07AtanArgument = N3.frac (-42406180187950464270157) (10538132936181250000000) := by simp only [q11EdgeS005G034082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (10538132936181250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-42406180187950464270157 : Int) * 1 < (0 : Int) * 10538132936181250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G034082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P07AtanPositive.lo = N3.frac (217173348217861675792785642787871165191494252135875553984850651330715715395341633265649872177354487815615839367399685358886238354847125249366327560270479899966796450657721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_641072187e23cedb
  have hBridge10 : q11EdgeS005G034082P07AtanPositive.hi = N3.frac (217173348218010496022730575302804680584909413239483776205052477588592869382693991947012449718666251513987564310103183370736761872775793564658048152119440112994734222182983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_055f71858bc1c569
  have hBridge11 : (-q11EdgeS005G034082P07AtanPositive.hi) = N3.frac (-217173348218010496022730575302804680584909413239483776205052477588592869382693991947012449718666251513987564310103183370736761872775793564658048152119440112994734222182983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (217173348218010496022730575302804680584909413239483776205052477588592869382693991947012449718666251513987564310103183370736761872775793564658048152119440112994734222182983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : (-1459299921590 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (-217173348218010496022730575302804680584909413239483776205052477588592869382693991947012449718666251513987564310103183370736761872775793564658048152119440112994734222182983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 157166143980394955966328832115039373518433089615970653357459229951907862890243858982254299645001866324265849210895726795404531066915243950469445400850405251095113542664192 rfl
  have hInt14 : (-217173348218010496022730575302804680584909413239483776205052477588592869382693991947012449718666251513987564310103183370736761872775793564658048152119440112994734222182983 : Int) * 1099511627776 < ((-1459299921590 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6463428032968092833768968281799231563685430629956474485974341243815622171732975761971665053174128836047639210763922750283270026290330812145060464365594748904886457335807 rfl
  have hBridge15 : (rdn (-q11EdgeS005G034082P07AtanPositive.hi)) = N3.frac (-1459299921590) 1099511627776 := root129_rdn_cert (-1459299921590 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G034082P07AtanPositive.lo) = N3.frac (-217173348217861675792785642787871165191494252135875553984850651330715715395341633265649872177354487815615839367399685358886238354847125249366327560270479899966796450657721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (217173348217861675792785642787871165191494252135875553984850651330715715395341633265649872177354487815615839367399685358886238354847125249366327560270479899966796450657721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((-1459299921588 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (-217173348217861675792785642787871165191494252135875553984850651330715715395341633265649872177354487815615839367399685358886238354847125249366327560270479899966796450657721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 157166145239783275503249970350057585221871569681686225560473981632185188046239570336745525240987043648815793928184928445236749176104969427483300895041986185269917467541503 rfl
  have hInt19 : (-217173348217861675792785642787871165191494252135875553984850651330715715395341633265649872177354487815615839367399685358886238354847125249366327560270479899966796450657721 : Int) * 1099511627776 ≤ (-1459299921588 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6463426773579773296847830046781019860246950564240902282959589563538297015737264407480439457188951511497694493474721100451051917100605335131204970174013814730082532458496 rfl
  have hBridge20 : (rup (-q11EdgeS005G034082P07AtanPositive.lo)) = N3.frac (-1459299921588) 1099511627776 := root129_rup_cert (-1459299921588 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082P07AtanValue.lo = N3.frac (-729649960795) (549755813888) := by simp only [q11EdgeS005G034082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G034082P07AtanValue.hi = N3.frac (-364824980397) (274877906944) := by simp only [q11EdgeS005G034082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1459299921590 : Int) * 549755813888 = (-729649960795 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G034082P07AtanPositive.hi)) = q11EdgeS005G034082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1459299921588 : Int) * 274877906944 = (-364824980397 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G034082P07AtanPositive.lo)) = q11EdgeS005G034082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G034082P07 : EV := ⟨⟨((293275589507 : Rat) / 549755813888), ((586551179017 : Rat) / 1099511627776)⟩, ⟨((64892280067 : Rat) / 274877906944), ((519138240539 : Rat) / 2199023255552)⟩, ⟨((-729649960795 : Rat) / 549755813888), ((-364824980397 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G034082P07AtU_exact : edge q11EdgeS005G034082P07U q11EdgeS005G034082Y = q11EdgeS005G034082P07 := by
  refine q11Edge082_exact q11EdgeS005G034082P07U q11EdgeS005G034082Y q11EdgeS005G034082P07LogArgument q11EdgeS005G034082P07AtanArgument q11EdgeS005G034082P07LogValue q11EdgeS005G034082P07AtanValue q11EdgeS005G034082P07
    q11EdgeS005G034082P07LogArgument_exact q11EdgeS005G034082P07AtanArgument_exact q11EdgeS005G034082P07LogValue_exact q11EdgeS005G034082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P07U = N3.frac (-42406180187950464270157) (34507571508744090550625) := by simp only [q11EdgeS005G034082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (34507571508744090550625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-42406180187950464270157 : Int) * 1 < (0 : Int) * 34507571508744090550625 := by decide +kernel
  have hBridge19 : q11EdgeS005G034082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082P07LogValue.lo = N3.frac (64892280067) (137438953472) := by simp only [q11EdgeS005G034082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082P07LogValue.hi = N3.frac (519138240539) (1099511627776) := by simp only [q11EdgeS005G034082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (64892280067 : Int) * (274877906944 : Int) = (64892280067 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.lo) = N3.frac (64892280067) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (519138240539 : Int) * (2199023255552 : Int) = (519138240539 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.hi) = N3.frac (519138240539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082P07AtanValue.lo = N3.frac (-729649960795) (549755813888) := by simp only [q11EdgeS005G034082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082P07AtanValue.hi = N3.frac (-364824980397) (274877906944) := by simp only [q11EdgeS005G034082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((519138240539 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1679885015013 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1679885015013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (34507571508744090550625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (75882952240351870437476867768320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-42406180187950464270157 : Int) * (-1679885015013 : Int) * (75882952240351870437476867768320000 : Int) = (71237506641679148832173012032867041 : Int) * 34507571508744090550625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.hi) - (1 : Rat))) = N3.frac (71237506641679148832173012032867041) (75882952240351870437476867768320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (-729649960795 : Int) * (237134225751099595117115211776 : Int) = (-96114353546714341243926171875 : Int) * 55212114413990544881 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082P07AtanValue.lo) = N3.frac (-96114353546714341243926171875) (237134225751099595117115211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (75882952240351870437476867768320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (75882952240351870437476867768320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((71237506641679148832173012032867041 : Int) * 237134225751099595117115211776 + (-96114353546714341243926171875 : Int) * 75882952240351870437476867768320000) * (75882952240351870437476867768320000 : Int) = (40480913506730559634116637032867041 : Int) * 75882952240351870437476867768320000 * 237134225751099595117115211776 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P07AtanValue.lo)) = N3.frac (40480913506730559634116637032867041) (75882952240351870437476867768320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((64892280067 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-209985626877 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.lo) - (1 : Rat)) = N3.frac (-209985626877) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (34507571508744090550625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (729643771541844908052662190080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-42406180187950464270157 : Int) * (-209985626877 : Int) * (729643771541844908052662190080000 : Int) = (684976025401984301660931379093053 : Int) * 34507571508744090550625 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.lo) - (1 : Rat))) = N3.frac (684976025401984301660931379093053) (729643771541844908052662190080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (118567112875549797558557605888 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (-364824980397 : Int) * (118567112875549797558557605888 : Int) = (-48057176773291307291111953125 : Int) * 55212114413990544881 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082P07AtanValue.hi) = N3.frac (-48057176773291307291111953125) (118567112875549797558557605888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (729643771541844908052662190080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (118567112875549797558557605888 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (9485369030043983804684608471040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((684976025401984301660931379093053 : Int) * 118567112875549797558557605888 + (-48057176773291307291111953125 : Int) * 729643771541844908052662190080000) * (9485369030043983804684608471040000 : Int) = (5060114188362491338303151678209689 : Int) * 729643771541844908052662190080000 * 118567112875549797558557605888 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P07AtanValue.hi)) = N3.frac (5060114188362491338303151678209689) (9485369030043983804684608471040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (75882952240351870437476867768320000 : Nat) := by decide +kernel
  have hInt79 : (586551179014 : Int) * 75882952240351870437476867768320000 ≤ (40480913506730559634116637032867041 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (40480913506730559634116637032867041 : Int) * 1099511627776 < ((586551179014 : Int)+1) * 75882952240351870437476867768320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P07AtanValue.lo))) = N3.frac (586551179014) 1099511627776 := root129_rdn_cert (586551179014 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (9485369030043983804684608471040000 : Nat) := by decide +kernel
  have hInt83 : ((586551179017 : Int)-1) * 9485369030043983804684608471040000 < (5060114188362491338303151678209689 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5060114188362491338303151678209689 : Int) * 1099511627776 ≤ (586551179017 : Int) * 9485369030043983804684608471040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P07AtanValue.hi))) = N3.frac (586551179017) 1099511627776 := root129_rup_cert (586551179017 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082P07.g.lo = N3.frac (293275589507) (549755813888) := by simp only [q11EdgeS005G034082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (586551179014 : Int) * 549755813888 = (293275589507 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P07AtanValue.lo))) = q11EdgeS005G034082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082P07.g.hi = N3.frac (586551179017) (1099511627776) := by simp only [q11EdgeS005G034082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (586551179017 : Int) * 1099511627776 = (586551179017 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P07AtanValue.hi))) = q11EdgeS005G034082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082P07.l.lo = N3.frac (64892280067) (274877906944) := by simp only [q11EdgeS005G034082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (64892280067 : Int) * 274877906944 = (64892280067 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.lo) = q11EdgeS005G034082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082P07.l.hi = N3.frac (519138240539) (2199023255552) := by simp only [q11EdgeS005G034082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (519138240539 : Int) * 2199023255552 = (519138240539 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P07LogValue.hi) = q11EdgeS005G034082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082P07.a.lo = N3.frac (-729649960795) (549755813888) := by simp only [q11EdgeS005G034082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-729649960795 : Int) * 549755813888 = (-729649960795 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082P07AtanValue.lo = q11EdgeS005G034082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082P07.a.hi = N3.frac (-364824980397) (274877906944) := by simp only [q11EdgeS005G034082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-364824980397 : Int) * 274877906944 = (-364824980397 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082P07AtanValue.hi = q11EdgeS005G034082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082P07_exact : edge (q11EdgeS005G034082X - pinnedEdge 7) q11EdgeS005G034082Y = q11EdgeS005G034082P07 := by
  rw [q11EdgeS005G034082P07U_exact]
  exact q11EdgeS005G034082P07AtU_exact

end Li2Lean.P0.Q11Data
end
