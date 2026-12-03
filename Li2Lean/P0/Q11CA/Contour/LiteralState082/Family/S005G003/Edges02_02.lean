/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G003.Coordinates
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

def q11EdgeS005G003082P02U : Rat := ((7449562724523477285149 : Rat) / 8202764188675058005000)
def q11EdgeS005G003082P02LogArgument : Rat := ((139474063195764012336989946839818967455952201 : Rat) / 67285340335009982600929153190114580025000000)
def q11EdgeS005G003082P02AtanArgument : Rat := ((7449562724523477285149 : Rat) / 9163955391050000000000)
theorem q11EdgeS005G003082P02U_exact : q11EdgeS005G003082X - pinnedEdge 2 = q11EdgeS005G003082P02U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 32 - (16 : Int) * 8202764188675058005000) * (8202764188675058005000 : Int) = (7449562724523477285149 : Int) * 8202764188675058005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X - pinnedEdge 2) = N3.frac (7449562724523477285149) (8202764188675058005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082P02U = N3.frac (7449562724523477285149) (8202764188675058005000) := by simp only [q11EdgeS005G003082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7449562724523477285149 : Int) * 8202764188675058005000 = (7449562724523477285149 : Int) * 8202764188675058005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X - pinnedEdge 2) = q11EdgeS005G003082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082P02LogArgument_exact : q11EdgeS005G003082P02U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082P02LogArgument := by
  have hBridge1 : q11EdgeS005G003082P02U = N3.frac (7449562724523477285149) (8202764188675058005000) := by simp only [q11EdgeS005G003082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7449562724523477285149 : Int) * (7449562724523477285149 : Int) * (67285340335009982600929153190114580025000000 : Int) = (55495984786609653916887446839818967455952201 : Int) * 8202764188675058005000 * 8202764188675058005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P02U * q11EdgeS005G003082P02U) = N3.frac (55495984786609653916887446839818967455952201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02U ^ 2) = (q11EdgeS005G003082P02U * q11EdgeS005G003082P02U) := pow_two q11EdgeS005G003082P02U
  have hBridge8 : (q11EdgeS005G003082P02U ^ 2) = N3.frac (55495984786609653916887446839818967455952201) (67285340335009982600929153190114580025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1832791078210000000 : Int) * (1832791078210000000 : Int) * (2691413613400399304037166127604583201 : Int) = (3359123136366174336804100000000000000 : Int) * 1640552837735011601 * 1640552837735011601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G003082Y * q11EdgeS005G003082Y) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G003082Y ^ 2) = (q11EdgeS005G003082Y * q11EdgeS005G003082Y) := pow_two q11EdgeS005G003082Y
  have hBridge16 : (q11EdgeS005G003082Y ^ 2) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := hBridge15.trans hBridge14
  have hInt17 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((55495984786609653916887446839818967455952201 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 67285340335009982600929153190114580025000000) * (67285340335009982600929153190114580025000000 : Int) = (139474063195764012336989946839818967455952201 : Int) * 67285340335009982600929153190114580025000000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082P02U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (139474063195764012336989946839818967455952201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082P02LogArgument = N3.frac (139474063195764012336989946839818967455952201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (139474063195764012336989946839818967455952201 : Int) * 67285340335009982600929153190114580025000000 = (139474063195764012336989946839818967455952201 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082P02U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082P02AtanArgument_exact : q11EdgeS005G003082P02U / q11EdgeS005G003082Y = q11EdgeS005G003082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G003082P02U = N3.frac (7449562724523477285149) (8202764188675058005000) := by simp only [q11EdgeS005G003082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7449562724523477285149 : Int) * 1640552837735011601 * (9163955391050000000000 : Int) = (7449562724523477285149 : Int) * 8202764188675058005000 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P02U / q11EdgeS005G003082Y) = N3.frac (7449562724523477285149) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082P02AtanArgument = N3.frac (7449562724523477285149) (9163955391050000000000) := by simp only [q11EdgeS005G003082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7449562724523477285149 : Int) * 9163955391050000000000 = (7449562724523477285149 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P02U / q11EdgeS005G003082Y) = q11EdgeS005G003082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082P02LogK : Int := 1
def q11EdgeS005G003082P02LogDown : Rat := ((569787391627 : Rat) / 549755813888)
def q11EdgeS005G003082P02LogUp : Rat := ((1139574783255 : Rat) / 1099511627776)
def q11EdgeS005G003082P02LogY : Rat := ((20031577739 : Rat) / 1119543205515)
theorem q11EdgeS005G003082P02LogK_exact : logRed q11EdgeS005G003082P02LogArgument = q11EdgeS005G003082P02LogK := by
  have hBridge1 : q11EdgeS005G003082P02LogArgument = N3.frac (139474063195764012336989946839818967455952201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (67285340335009982600929153190114580025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-22657398720007868412781484664339666719112199 : Int) * 139474063195764012336989946839818967455952201 + (46965943029966710798256169332722244526144356 : Int) * 67285340335009982600929153190114580025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082P02LogArgument.num = (139474063195764012336989946839818967455952201 : Int) ∧ q11EdgeS005G003082P02LogArgument.den = (67285340335009982600929153190114580025000000 : Nat) := N3.canonical hInt2 (-22657398720007868412781484664339666719112199) (46965943029966710798256169332722244526144356) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 139474063195764012336989946839818967455952201 := by decide +kernel
  have hInt6 : (139474063195764012336989946839818967455952201 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 139474063195764012336989946839818967455952201 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 67285340335009982600929153190114580025000000 := by decide +kernel
  have hInt9 : (67285340335009982600929153190114580025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 67285340335009982600929153190114580025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (134570680670019965201858306380229160050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (139474063195764012336989946839818967455952201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (139474063195764012336989946839818967455952201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P02LogArgument / pow2z (1 : Int)) = N3.frac (139474063195764012336989946839818967455952201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (134570680670019965201858306380229160050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (139474063195764012336989946839818967455952201 : Int) * 3 ≤ (4 : Int) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (134570680670019965201858306380229160050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 134570680670019965201858306380229160050000000 ≤ (139474063195764012336989946839818967455952201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 139474063195764012336989946839818967455952201 : Int) - (Nat.log2 67285340335009982600929153190114580025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G003082P02LogDown_exact : rdn (q11EdgeS005G003082P02LogArgument / pow2z q11EdgeS005G003082P02LogK) = q11EdgeS005G003082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P02LogArgument = N3.frac (139474063195764012336989946839818967455952201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (134570680670019965201858306380229160050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (139474063195764012336989946839818967455952201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (139474063195764012336989946839818967455952201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P02LogArgument / pow2z q11EdgeS005G003082P02LogK) = N3.frac (139474063195764012336989946839818967455952201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (134570680670019965201858306380229160050000000 : Nat) := by decide +kernel
  have hInt17 : (1139574783254 : Int) * 134570680670019965201858306380229160050000000 ≤ (139474063195764012336989946839818967455952201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (139474063195764012336989946839818967455952201 : Int) * 1099511627776 < ((1139574783254 : Int)+1) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082P02LogArgument / pow2z q11EdgeS005G003082P02LogK)) = N3.frac (1139574783254) 1099511627776 := root129_rdn_cert (1139574783254 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P02LogDown = N3.frac (569787391627) (549755813888) := by simp only [q11EdgeS005G003082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1139574783254 : Int) * 549755813888 = (569787391627 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082P02LogArgument / pow2z q11EdgeS005G003082P02LogK)) = q11EdgeS005G003082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P02LogUp_exact : rup (q11EdgeS005G003082P02LogArgument / pow2z q11EdgeS005G003082P02LogK) = q11EdgeS005G003082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P02LogArgument = N3.frac (139474063195764012336989946839818967455952201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (134570680670019965201858306380229160050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (139474063195764012336989946839818967455952201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (139474063195764012336989946839818967455952201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P02LogArgument / pow2z q11EdgeS005G003082P02LogK) = N3.frac (139474063195764012336989946839818967455952201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (134570680670019965201858306380229160050000000 : Nat) := by decide +kernel
  have hInt17 : ((1139574783255 : Int)-1) * 134570680670019965201858306380229160050000000 < (139474063195764012336989946839818967455952201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (139474063195764012336989946839818967455952201 : Int) * 1099511627776 ≤ (1139574783255 : Int) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082P02LogArgument / pow2z q11EdgeS005G003082P02LogK)) = N3.frac (1139574783255) 1099511627776 := root129_rup_cert (1139574783255 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P02LogUp = N3.frac (1139574783255) (1099511627776) := by simp only [q11EdgeS005G003082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1139574783255 : Int) * 1099511627776 = (1139574783255 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082P02LogArgument / pow2z q11EdgeS005G003082P02LogK)) = q11EdgeS005G003082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P02LogY_exact : logCoordinate q11EdgeS005G003082P02LogDown = q11EdgeS005G003082P02LogY := by
  have hBridge1 : q11EdgeS005G003082P02LogDown = N3.frac (569787391627) (549755813888) := by simp only [q11EdgeS005G003082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((569787391627 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (20031577739 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082P02LogDown - (1 : Rat)) = N3.frac (20031577739) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((569787391627 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1119543205515 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P02LogDown + (1 : Rat)) = N3.frac (1119543205515) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20031577739 : Int) * 549755813888 * (1119543205515 : Int) = (20031577739 : Int) * 549755813888 * (1119543205515 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082P02LogDown - (1 : Rat)) / (q11EdgeS005G003082P02LogDown + (1 : Rat))) = N3.frac (20031577739) (1119543205515) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082P02LogDown = ((q11EdgeS005G003082P02LogDown - (1 : Rat)) / (q11EdgeS005G003082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082P02LogDown = N3.frac (20031577739) (1119543205515) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20031577739 : Int) * 1119543205515 = (20031577739 : Int) * 1119543205515 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082P02LogDown = q11EdgeS005G003082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082P02LogH0 : Rat := ((3780986387518213191223714074020512584456643716229696792391296156110274630226159288008072074398486082412541780228382765764 : Rat) / 3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875)
def q11EdgeS005G003082P02LogH1 : Rat := ((1005632321470573812304007955068483480224467106593649845940644231731045560057821188911139393193809 : Rat) / 3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875)
def q11EdgeS005G003082P02LogH2 : Rat := ((481420576829165909009281032312615402860763133011027175686050062178460704 : Rat) / 2406552426329055641538546635686553634116569052025094636543388051423296875)
def q11EdgeS005G003082P02LogH3 : Rat := ((274361851740100540070234523629717359558957419449 : Rat) / 1920054738056656552049180085632441848647803311875)
def q11EdgeS005G003082P02LogH4 : Rat := ((170256274766953570293044 : Rat) / 1531905208795868532285275)
def q11EdgeS005G003082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P02LogP1 : Rat := ((401264106713600352121 : Rat) / 1253376989014801526415225)
def q11EdgeS005G003082P02LogP2 : Rat := ((161012883336663651179462000199215189198641 : Rat) / 1570953876591809906222056433699270603439111800625)
def q11EdgeS005G003082P02LogP3 : Rat := ((64608690801467487258283339941915505100912468439947853414667561 : Rat) / 1968997439723772797622447247379907518822647406202350157171862951164515625)
def q11EdgeS005G003082P02LogP4 : Rat := ((25925148600386059268765468107530889338394929560049599204201713891450329755756246881 : Rat) / 2467896082378835508419711107523771576048893422305332569194616757604088897657738227198129750390625)
def q11EdgeS005G003082P02LogP5 : Rat := ((10402831594551258497368931494570507996255411008609182199344697774663862028499381243708975086927007984601 : Rat) / 3093204160933409435922742282631349610766022999653469900147166037893068431676132454456939936976924516368248771699697265625)
def q11EdgeS005G003082P02LogP6 : Rat := ((4174282927079629501048889617050241611654320151821829243806256118316905594827607792260969805173385684274911513342252145688721 : Rat) / 3876950917638772291396774900585498709066927824794859458324876351205831736089981374627801846008797723565402055636220513078382932623284140869140625)
theorem q11EdgeS005G003082P02LogH6_exact : hsum (q11EdgeS005G003082P02LogY ^ 2) 6 0 = q11EdgeS005G003082P02LogH6 := by
  have hBridge1 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge8 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082P02LogH5_exact : hsum (q11EdgeS005G003082P02LogY ^ 2) 5 1 = q11EdgeS005G003082P02LogH5 := by
  have hBridge1 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge8 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (401264106713600352121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1253376989014801526415225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH6)) = q11EdgeS005G003082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P02LogY ^ 2) 5 0 q11EdgeS005G003082P02LogH6 q11EdgeS005G003082P02LogH5 q11EdgeS005G003082P02LogH6_exact hBridge32
theorem q11EdgeS005G003082P02LogH4_exact : hsum (q11EdgeS005G003082P02LogY ^ 2) 4 2 = q11EdgeS005G003082P02LogH4 := by
  have hBridge1 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge8 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P02LogH4 = N3.frac (170256274766953570293044) (1531905208795868532285275) := by simp only [q11EdgeS005G003082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13787146879162816790567475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (401264106713600352121 : Int) * (1 : Int) * (13787146879162816790567475 : Int) = (401264106713600352121 : Int) * 1253376989014801526415225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH5) = N3.frac (401264106713600352121) (13787146879162816790567475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13787146879162816790567475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1531905208795868532285275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13787146879162816790567475 + (401264106713600352121 : Int) * 9) * (1531905208795868532285275 : Int) = (170256274766953570293044 : Int) * 9 * 13787146879162816790567475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH5)) = N3.frac (170256274766953570293044) (1531905208795868532285275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1531905208795868532285275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1531905208795868532285275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (170256274766953570293044 : Int) * 1531905208795868532285275 = (170256274766953570293044 : Int) * 1531905208795868532285275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH5)) = q11EdgeS005G003082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P02LogY ^ 2) 4 1 q11EdgeS005G003082P02LogH5 q11EdgeS005G003082P02LogH4 q11EdgeS005G003082P02LogH5_exact hBridge32
theorem q11EdgeS005G003082P02LogH3_exact : hsum (q11EdgeS005G003082P02LogY ^ 2) 3 3 = q11EdgeS005G003082P02LogH3 := by
  have hBridge1 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge8 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P02LogH3 = N3.frac (274361851740100540070234523629717359558957419449) (1920054738056656552049180085632441848647803311875) := by simp only [q11EdgeS005G003082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P02LogH4 = N3.frac (170256274766953570293044) (1531905208795868532285275) := by simp only [q11EdgeS005G003082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1531905208795868532285275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1920054738056656552049180085632441848647803311875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (401264106713600352121 : Int) * (170256274766953570293044 : Int) * (1920054738056656552049180085632441848647803311875 : Int) = (68317732006746920351654253654238323556946324 : Int) * 1253376989014801526415225 * 1531905208795868532285275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH4) = N3.frac (68317732006746920351654253654238323556946324) (1920054738056656552049180085632441848647803311875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1920054738056656552049180085632441848647803311875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1920054738056656552049180085632441848647803311875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1920054738056656552049180085632441848647803311875 + (68317732006746920351654253654238323556946324 : Int) * 7) * (1920054738056656552049180085632441848647803311875 : Int) = (274361851740100540070234523629717359558957419449 : Int) * 7 * 1920054738056656552049180085632441848647803311875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH4)) = N3.frac (274361851740100540070234523629717359558957419449) (1920054738056656552049180085632441848647803311875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1920054738056656552049180085632441848647803311875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1920054738056656552049180085632441848647803311875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (274361851740100540070234523629717359558957419449 : Int) * 1920054738056656552049180085632441848647803311875 = (274361851740100540070234523629717359558957419449 : Int) * 1920054738056656552049180085632441848647803311875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH4)) = q11EdgeS005G003082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P02LogY ^ 2) 3 2 q11EdgeS005G003082P02LogH4 q11EdgeS005G003082P02LogH3 q11EdgeS005G003082P02LogH4_exact hBridge32
theorem q11EdgeS005G003082P02LogH2_exact : hsum (q11EdgeS005G003082P02LogY ^ 2) 2 4 = q11EdgeS005G003082P02LogH2 := by
  have hBridge1 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge8 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P02LogH2 = N3.frac (481420576829165909009281032312615402860763133011027175686050062178460704) (2406552426329055641538546635686553634116569052025094636543388051423296875) := by simp only [q11EdgeS005G003082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P02LogH3 = N3.frac (274361851740100540070234523629717359558957419449) (1920054738056656552049180085632441848647803311875) := by simp only [q11EdgeS005G003082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1920054738056656552049180085632441848647803311875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2406552426329055641538546635686553634116569052025094636543388051423296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (401264106713600352121 : Int) * (274361851740100540070234523629717359558957419449 : Int) * (2406552426329055641538546635686553634116569052025094636543388051423296875 : Int) = (110091563354780701571705175304676037449322606008248377372451893801329 : Int) * 1253376989014801526415225 * 1920054738056656552049180085632441848647803311875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH3) = N3.frac (110091563354780701571705175304676037449322606008248377372451893801329) (2406552426329055641538546635686553634116569052025094636543388051423296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2406552426329055641538546635686553634116569052025094636543388051423296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2406552426329055641538546635686553634116569052025094636543388051423296875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2406552426329055641538546635686553634116569052025094636543388051423296875 + (110091563354780701571705175304676037449322606008248377372451893801329 : Int) * 5) * (2406552426329055641538546635686553634116569052025094636543388051423296875 : Int) = (481420576829165909009281032312615402860763133011027175686050062178460704 : Int) * 5 * 2406552426329055641538546635686553634116569052025094636543388051423296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH3)) = N3.frac (481420576829165909009281032312615402860763133011027175686050062178460704) (2406552426329055641538546635686553634116569052025094636543388051423296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2406552426329055641538546635686553634116569052025094636543388051423296875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2406552426329055641538546635686553634116569052025094636543388051423296875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (481420576829165909009281032312615402860763133011027175686050062178460704 : Int) * 2406552426329055641538546635686553634116569052025094636543388051423296875 = (481420576829165909009281032312615402860763133011027175686050062178460704 : Int) * 2406552426329055641538546635686553634116569052025094636543388051423296875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH3)) = q11EdgeS005G003082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P02LogY ^ 2) 2 3 q11EdgeS005G003082P02LogH3 q11EdgeS005G003082P02LogH2 q11EdgeS005G003082P02LogH3_exact hBridge32
theorem q11EdgeS005G003082P02LogH1_exact : hsum (q11EdgeS005G003082P02LogY ^ 2) 1 5 = q11EdgeS005G003082P02LogH1 := by
  have hBridge1 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge8 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P02LogH1 = N3.frac (1005632321470573812304007955068483480224467106593649845940644231731045560057821188911139393193809) (3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875) := by simp only [q11EdgeS005G003082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P02LogH2 = N3.frac (481420576829165909009281032312615402860763133011027175686050062178460704) (2406552426329055641538546635686553634116569052025094636543388051423296875) := by simp only [q11EdgeS005G003082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2406552426329055641538546635686553634116569052025094636543388051423296875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (401264106713600352121 : Int) * (481420576829165909009281032312615402860763133011027175686050062178460704 : Int) * (3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875 : Int) = (193176797714901466347874225465430723066082691477317750244811966416749900964874126716161553184 : Int) * 1253376989014801526415225 * 2406552426329055641538546635686553634116569052025094636543388051423296875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH2) = N3.frac (193176797714901466347874225465430723066082691477317750244811966416749900964874126716161553184) (3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875 + (193176797714901466347874225465430723066082691477317750244811966416749900964874126716161553184 : Int) * 3) * (3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875 : Int) = (1005632321470573812304007955068483480224467106593649845940644231731045560057821188911139393193809 : Int) * 3 * 3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH2)) = N3.frac (1005632321470573812304007955068483480224467106593649845940644231731045560057821188911139393193809) (3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1005632321470573812304007955068483480224467106593649845940644231731045560057821188911139393193809 : Int) * 3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875 = (1005632321470573812304007955068483480224467106593649845940644231731045560057821188911139393193809 : Int) * 3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH2)) = q11EdgeS005G003082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P02LogY ^ 2) 1 4 q11EdgeS005G003082P02LogH2 q11EdgeS005G003082P02LogH1 q11EdgeS005G003082P02LogH2_exact hBridge32
theorem q11EdgeS005G003082P02LogH0_exact : hsum (q11EdgeS005G003082P02LogY ^ 2) 0 6 = q11EdgeS005G003082P02LogH0 := by
  have hBridge1 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge8 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P02LogH0 = N3.frac (3780986387518213191223714074020512584456643716229696792391296156110274630226159288008072074398486082412541780228382765764) (3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875) := by simp only [q11EdgeS005G003082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P02LogH1 = N3.frac (1005632321470573812304007955068483480224467106593649845940644231731045560057821188911139393193809) (3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875) := by simp only [q11EdgeS005G003082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (401264106713600352121 : Int) * (1005632321470573812304007955068483480224467106593649845940644231731045560057821188911139393193809 : Int) * (3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875 : Int) = (403524155157213984806839693307504631504494431011358878093220907635435955330732560701040315578340184682170373197218889 : Int) * 1253376989014801526415225 * 3016317434018576732512980242529054148504203071706517584571198259293886430470568944353269694921875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH1) = N3.frac (403524155157213984806839693307504631504494431011358878093220907635435955330732560701040315578340184682170373197218889) (3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875 + (403524155157213984806839693307504631504494431011358878093220907635435955330732560701040315578340184682170373197218889 : Int) * 1) * (3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875 : Int) = (3780986387518213191223714074020512584456643716229696792391296156110274630226159288008072074398486082412541780228382765764 : Int) * 1 * 3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH1)) = N3.frac (3780986387518213191223714074020512584456643716229696792391296156110274630226159288008072074398486082412541780228382765764) (3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3780986387518213191223714074020512584456643716229696792391296156110274630226159288008072074398486082412541780228382765764 : Int) * 3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875 = (3780986387518213191223714074020512584456643716229696792391296156110274630226159288008072074398486082412541780228382765764 : Int) * 3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P02LogY ^ 2) * q11EdgeS005G003082P02LogH1)) = q11EdgeS005G003082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P02LogY ^ 2) 0 5 q11EdgeS005G003082P02LogH1 q11EdgeS005G003082P02LogH0 q11EdgeS005G003082P02LogH1_exact hBridge32
theorem q11EdgeS005G003082P02LogP0_exact : (q11EdgeS005G003082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P02LogP0 := by
  have hBridge1 : q11EdgeS005G003082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082P02LogP1_exact : (q11EdgeS005G003082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P02LogP1 := by
  have hBridge1 : q11EdgeS005G003082P02LogP1 = N3.frac (401264106713600352121) (1253376989014801526415225) := by simp only [q11EdgeS005G003082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge10 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (401264106713600352121 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1 * 1253376989014801526415225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P02LogP0 * (q11EdgeS005G003082P02LogY ^ 2)) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (401264106713600352121 : Int) * 1253376989014801526415225 = (401264106713600352121 : Int) * 1253376989014801526415225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P02LogP0 * (q11EdgeS005G003082P02LogY ^ 2)) = q11EdgeS005G003082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P02LogY ^ 2) 0 q11EdgeS005G003082P02LogP0 q11EdgeS005G003082P02LogP1 q11EdgeS005G003082P02LogP0_exact hBridge19
theorem q11EdgeS005G003082P02LogP2_exact : (q11EdgeS005G003082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P02LogP2 := by
  have hBridge1 : q11EdgeS005G003082P02LogP2 = N3.frac (161012883336663651179462000199215189198641) (1570953876591809906222056433699270603439111800625) := by simp only [q11EdgeS005G003082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P02LogP1 = N3.frac (401264106713600352121) (1253376989014801526415225) := by simp only [q11EdgeS005G003082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge10 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge9.trans hBridge8
  have hInt11 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1570953876591809906222056433699270603439111800625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (401264106713600352121 : Int) * (401264106713600352121 : Int) * (1570953876591809906222056433699270603439111800625 : Int) = (161012883336663651179462000199215189198641 : Int) * 1253376989014801526415225 * 1253376989014801526415225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P02LogP1 * (q11EdgeS005G003082P02LogY ^ 2)) = N3.frac (161012883336663651179462000199215189198641) (1570953876591809906222056433699270603439111800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1570953876591809906222056433699270603439111800625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1570953876591809906222056433699270603439111800625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (161012883336663651179462000199215189198641 : Int) * 1570953876591809906222056433699270603439111800625 = (161012883336663651179462000199215189198641 : Int) * 1570953876591809906222056433699270603439111800625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P02LogP1 * (q11EdgeS005G003082P02LogY ^ 2)) = q11EdgeS005G003082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P02LogY ^ 2) 1 q11EdgeS005G003082P02LogP1 q11EdgeS005G003082P02LogP2 q11EdgeS005G003082P02LogP1_exact hBridge19
theorem q11EdgeS005G003082P02LogP3_exact : (q11EdgeS005G003082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P02LogP3 := by
  have hBridge1 : q11EdgeS005G003082P02LogP3 = N3.frac (64608690801467487258283339941915505100912468439947853414667561) (1968997439723772797622447247379907518822647406202350157171862951164515625) := by simp only [q11EdgeS005G003082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P02LogP2 = N3.frac (161012883336663651179462000199215189198641) (1570953876591809906222056433699270603439111800625) := by simp only [q11EdgeS005G003082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge10 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge9.trans hBridge8
  have hInt11 : (1570953876591809906222056433699270603439111800625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1968997439723772797622447247379907518822647406202350157171862951164515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (161012883336663651179462000199215189198641 : Int) * (401264106713600352121 : Int) * (1968997439723772797622447247379907518822647406202350157171862951164515625 : Int) = (64608690801467487258283339941915505100912468439947853414667561 : Int) * 1570953876591809906222056433699270603439111800625 * 1253376989014801526415225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P02LogP2 * (q11EdgeS005G003082P02LogY ^ 2)) = N3.frac (64608690801467487258283339941915505100912468439947853414667561) (1968997439723772797622447247379907518822647406202350157171862951164515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1968997439723772797622447247379907518822647406202350157171862951164515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1968997439723772797622447247379907518822647406202350157171862951164515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (64608690801467487258283339941915505100912468439947853414667561 : Int) * 1968997439723772797622447247379907518822647406202350157171862951164515625 = (64608690801467487258283339941915505100912468439947853414667561 : Int) * 1968997439723772797622447247379907518822647406202350157171862951164515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P02LogP2 * (q11EdgeS005G003082P02LogY ^ 2)) = q11EdgeS005G003082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P02LogY ^ 2) 2 q11EdgeS005G003082P02LogP2 q11EdgeS005G003082P02LogP3 q11EdgeS005G003082P02LogP2_exact hBridge19
theorem q11EdgeS005G003082P02LogP4_exact : (q11EdgeS005G003082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P02LogP4 := by
  have hBridge1 : q11EdgeS005G003082P02LogP4 = N3.frac (25925148600386059268765468107530889338394929560049599204201713891450329755756246881) (2467896082378835508419711107523771576048893422305332569194616757604088897657738227198129750390625) := by simp only [q11EdgeS005G003082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P02LogP3 = N3.frac (64608690801467487258283339941915505100912468439947853414667561) (1968997439723772797622447247379907518822647406202350157171862951164515625) := by simp only [q11EdgeS005G003082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge10 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge9.trans hBridge8
  have hInt11 : (1968997439723772797622447247379907518822647406202350157171862951164515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2467896082378835508419711107523771576048893422305332569194616757604088897657738227198129750390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (64608690801467487258283339941915505100912468439947853414667561 : Int) * (401264106713600352121 : Int) * (2467896082378835508419711107523771576048893422305332569194616757604088897657738227198129750390625 : Int) = (25925148600386059268765468107530889338394929560049599204201713891450329755756246881 : Int) * 1968997439723772797622447247379907518822647406202350157171862951164515625 * 1253376989014801526415225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P02LogP3 * (q11EdgeS005G003082P02LogY ^ 2)) = N3.frac (25925148600386059268765468107530889338394929560049599204201713891450329755756246881) (2467896082378835508419711107523771576048893422305332569194616757604088897657738227198129750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2467896082378835508419711107523771576048893422305332569194616757604088897657738227198129750390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2467896082378835508419711107523771576048893422305332569194616757604088897657738227198129750390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25925148600386059268765468107530889338394929560049599204201713891450329755756246881 : Int) * 2467896082378835508419711107523771576048893422305332569194616757604088897657738227198129750390625 = (25925148600386059268765468107530889338394929560049599204201713891450329755756246881 : Int) * 2467896082378835508419711107523771576048893422305332569194616757604088897657738227198129750390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P02LogP3 * (q11EdgeS005G003082P02LogY ^ 2)) = q11EdgeS005G003082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P02LogY ^ 2) 3 q11EdgeS005G003082P02LogP3 q11EdgeS005G003082P02LogP4 q11EdgeS005G003082P02LogP3_exact hBridge19
theorem q11EdgeS005G003082P02LogP5_exact : (q11EdgeS005G003082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P02LogP5 := by
  have hBridge1 : q11EdgeS005G003082P02LogP5 = N3.frac (10402831594551258497368931494570507996255411008609182199344697774663862028499381243708975086927007984601) (3093204160933409435922742282631349610766022999653469900147166037893068431676132454456939936976924516368248771699697265625) := by simp only [q11EdgeS005G003082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P02LogP4 = N3.frac (25925148600386059268765468107530889338394929560049599204201713891450329755756246881) (2467896082378835508419711107523771576048893422305332569194616757604088897657738227198129750390625) := by simp only [q11EdgeS005G003082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge10 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge9.trans hBridge8
  have hInt11 : (2467896082378835508419711107523771576048893422305332569194616757604088897657738227198129750390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3093204160933409435922742282631349610766022999653469900147166037893068431676132454456939936976924516368248771699697265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25925148600386059268765468107530889338394929560049599204201713891450329755756246881 : Int) * (401264106713600352121 : Int) * (3093204160933409435922742282631349610766022999653469900147166037893068431676132454456939936976924516368248771699697265625 : Int) = (10402831594551258497368931494570507996255411008609182199344697774663862028499381243708975086927007984601 : Int) * 2467896082378835508419711107523771576048893422305332569194616757604088897657738227198129750390625 * 1253376989014801526415225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P02LogP4 * (q11EdgeS005G003082P02LogY ^ 2)) = N3.frac (10402831594551258497368931494570507996255411008609182199344697774663862028499381243708975086927007984601) (3093204160933409435922742282631349610766022999653469900147166037893068431676132454456939936976924516368248771699697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3093204160933409435922742282631349610766022999653469900147166037893068431676132454456939936976924516368248771699697265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3093204160933409435922742282631349610766022999653469900147166037893068431676132454456939936976924516368248771699697265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10402831594551258497368931494570507996255411008609182199344697774663862028499381243708975086927007984601 : Int) * 3093204160933409435922742282631349610766022999653469900147166037893068431676132454456939936976924516368248771699697265625 = (10402831594551258497368931494570507996255411008609182199344697774663862028499381243708975086927007984601 : Int) * 3093204160933409435922742282631349610766022999653469900147166037893068431676132454456939936976924516368248771699697265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P02LogP4 * (q11EdgeS005G003082P02LogY ^ 2)) = q11EdgeS005G003082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P02LogY ^ 2) 4 q11EdgeS005G003082P02LogP4 q11EdgeS005G003082P02LogP5 q11EdgeS005G003082P02LogP4_exact hBridge19
theorem q11EdgeS005G003082P02LogP6_exact : (q11EdgeS005G003082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P02LogP6 := by
  have hBridge1 : q11EdgeS005G003082P02LogP6 = N3.frac (4174282927079629501048889617050241611654320151821829243806256118316905594827607792260969805173385684274911513342252145688721) (3876950917638772291396774900585498709066927824794859458324876351205831736089981374627801846008797723565402055636220513078382932623284140869140625) := by simp only [q11EdgeS005G003082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P02LogP5 = N3.frac (10402831594551258497368931494570507996255411008609182199344697774663862028499381243708975086927007984601) (3093204160933409435922742282631349610766022999653469900147166037893068431676132454456939936976924516368248771699697265625) := by simp only [q11EdgeS005G003082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge10 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge9.trans hBridge8
  have hInt11 : (3093204160933409435922742282631349610766022999653469900147166037893068431676132454456939936976924516368248771699697265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3876950917638772291396774900585498709066927824794859458324876351205831736089981374627801846008797723565402055636220513078382932623284140869140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10402831594551258497368931494570507996255411008609182199344697774663862028499381243708975086927007984601 : Int) * (401264106713600352121 : Int) * (3876950917638772291396774900585498709066927824794859458324876351205831736089981374627801846008797723565402055636220513078382932623284140869140625 : Int) = (4174282927079629501048889617050241611654320151821829243806256118316905594827607792260969805173385684274911513342252145688721 : Int) * 3093204160933409435922742282631349610766022999653469900147166037893068431676132454456939936976924516368248771699697265625 * 1253376989014801526415225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P02LogP5 * (q11EdgeS005G003082P02LogY ^ 2)) = N3.frac (4174282927079629501048889617050241611654320151821829243806256118316905594827607792260969805173385684274911513342252145688721) (3876950917638772291396774900585498709066927824794859458324876351205831736089981374627801846008797723565402055636220513078382932623284140869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3876950917638772291396774900585498709066927824794859458324876351205831736089981374627801846008797723565402055636220513078382932623284140869140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3876950917638772291396774900585498709066927824794859458324876351205831736089981374627801846008797723565402055636220513078382932623284140869140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4174282927079629501048889617050241611654320151821829243806256118316905594827607792260969805173385684274911513342252145688721 : Int) * 3876950917638772291396774900585498709066927824794859458324876351205831736089981374627801846008797723565402055636220513078382932623284140869140625 = (4174282927079629501048889617050241611654320151821829243806256118316905594827607792260969805173385684274911513342252145688721 : Int) * 3876950917638772291396774900585498709066927824794859458324876351205831736089981374627801846008797723565402055636220513078382932623284140869140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P02LogP5 * (q11EdgeS005G003082P02LogY ^ 2)) = q11EdgeS005G003082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P02LogY ^ 2) 5 q11EdgeS005G003082P02LogP5 q11EdgeS005G003082P02LogP6 q11EdgeS005G003082P02LogP5_exact hBridge19
def q11EdgeS005G003082P02LogPositive : QI := ⟨((100184238065 : Rat) / 137438953472), ((400736952261 : Rat) / 549755813888)⟩
theorem q11EdgeS005G003082P02LogPositive_exact : logPos q11EdgeS005G003082P02LogArgument q11EdgeS005G003082P02LogK = q11EdgeS005G003082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082P02LogArgument q11EdgeS005G003082P02LogK q11EdgeS005G003082P02LogDown q11EdgeS005G003082P02LogUp q11EdgeS005G003082P02LogY q11EdgeS005G003082P02LogH0 q11EdgeS005G003082P02LogP6 q11EdgeS005G003082P02LogPositive
    q11EdgeS005G003082P02LogDown_exact q11EdgeS005G003082P02LogUp_exact q11EdgeS005G003082P02LogY_exact q11EdgeS005G003082P02LogH0_exact q11EdgeS005G003082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P02LogDown = N3.frac (569787391627) (549755813888) := by simp only [q11EdgeS005G003082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P02LogUp = N3.frac (1139574783255) (1099511627776) := by simp only [q11EdgeS005G003082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P02LogY = N3.frac (20031577739) (1119543205515) := by simp only [q11EdgeS005G003082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082P02LogH0 = N3.frac (3780986387518213191223714074020512584456643716229696792391296156110274630226159288008072074398486082412541780228382765764) (3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875) := by simp only [q11EdgeS005G003082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P02LogP6 = N3.frac (4174282927079629501048889617050241611654320151821829243806256118316905594827607792260969805173385684274911513342252145688721) (3876950917638772291396774900585498709066927824794859458324876351205831736089981374627801846008797723565402055636220513078382932623284140869140625) := by simp only [q11EdgeS005G003082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (569787391627 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1119543205515 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1119543205515 ≤ (20031577739 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G003082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20031577739 : Int) * (3780986387518213191223714074020512584456643716229696792391296156110274630226159288008072074398486082412541780228382765764 : Int) * (4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625 : Int) = (75739122751671866818373101014050298116171061676681027277185192658094846112014788929130586217828265623756391339230302546649393727596 : Int) * 1119543205515 * 3780582863363055977238907234327205079825139221798685433513202935202639194270828555447371034082907742227859609855185546875 := by decide +kernel
  have hBridge21 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogH0) = N3.frac (75739122751671866818373101014050298116171061676681027277185192658094846112014788929130586217828265623756391339230302546649393727596) (4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (75739122751671866818373101014050298116171061676681027277185192658094846112014788929130586217828265623756391339230302546649393727596 : Int) * (4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625 : Int) = (151478245503343733636746202028100596232342123353362054554370385316189692224029577858261172435656531247512782678460605093298787455192 : Int) * 1 * 4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogH0)) = N3.frac (151478245503343733636746202028100596232342123353362054554370385316189692224029577858261172435656531247512782678460605093298787455192) (4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3876950917638772291396774900585498709066927824794859458324876351205831736089981374627801846008797723565402055636220513078382932623284140869140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4340414057957631885959507028934384675073682771643983255266948622494993797383895260627455368718923812331645072116744685951170808841737794995300513455810546875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20031577739 : Int) * (4174282927079629501048889617050241611654320151821829243806256118316905594827607792260969805173385684274911513342252145688721 : Int) * (4340414057957631885959507028934384675073682771643983255266948622494993797383895260627455368718923812331645072116744685951170808841737794995300513455810546875 : Int) = (83617472958376066593578614403571854712586162516413254974488603688609476260713261794077779227862359708382599826861459569703168406981819 : Int) * 1119543205515 * 3876950917638772291396774900585498709066927824794859458324876351205831736089981374627801846008797723565402055636220513078382932623284140869140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogP6) = N3.frac (83617472958376066593578614403571854712586162516413254974488603688609476260713261794077779227862359708382599826861459569703168406981819) (4340414057957631885959507028934384675073682771643983255266948622494993797383895260627455368718923812331645072116744685951170808841737794995300513455810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1119543205515 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (20031577739 : Int) * (20031577739 : Int) * (1253376989014801526415225 : Int) = (401264106713600352121 : Int) * 1119543205515 * 1119543205515 := by decide +kernel
  have hBridge36 : (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) = N3.frac (401264106713600352121) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G003082P02LogY ^ 2) = (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogY) := pow_two q11EdgeS005G003082P02LogY
  have hBridge38 : (q11EdgeS005G003082P02LogY ^ 2) = N3.frac (401264106713600352121) (1253376989014801526415225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1253376989014801526415225 - (401264106713600352121 : Int) * 1) * (1253376989014801526415225 : Int) = (1252975724908087926063104 : Int) * 1 * 1253376989014801526415225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G003082P02LogY ^ 2)) = N3.frac (1252975724908087926063104) (1253376989014801526415225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4340414057957631885959507028934384675073682771643983255266948622494993797383895260627455368718923812331645072116744685951170808841737794995300513455810546875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1253376989014801526415225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4339024490106140913182882557912895198007925045173056967600772628936444306209992906812437170088149014672576276046507151495587317017879528263489945600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1252975724908087926063104 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (83617472958376066593578614403571854712586162516413254974488603688609476260713261794077779227862359708382599826861459569703168406981819 : Int) * 1253376989014801526415225 * (4339024490106140913182882557912895198007925045173056967600772628936444306209992906812437170088149014672576276046507151495587317017879528263489945600000000000 : Int) = (83617472958376066593578614403571854712586162516413254974488603688609476260713261794077779227862359708382599826861459569703168406981819 : Int) * 4340414057957631885959507028934384675073682771643983255266948622494993797383895260627455368718923812331645072116744685951170808841737794995300513455810546875 * (1252975724908087926063104 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogP6) / ((1 : Rat) - (q11EdgeS005G003082P02LogY ^ 2))) = N3.frac (83617472958376066593578614403571854712586162516413254974488603688609476260713261794077779227862359708382599826861459569703168406981819) (4339024490106140913182882557912895198007925045173056967600772628936444306209992906812437170088149014672576276046507151495587317017879528263489945600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4339024490106140913182882557912895198007925045173056967600772628936444306209992906812437170088149014672576276046507151495587317017879528263489945600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2169512245053070456591441278956447599003962522586528483800386314468222153104996453406218585044074507336288138023253575747793658508939764131744972800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (83617472958376066593578614403571854712586162516413254974488603688609476260713261794077779227862359708382599826861459569703168406981819 : Int) * (2169512245053070456591441278956447599003962522586528483800386314468222153104996453406218585044074507336288138023253575747793658508939764131744972800000000000 : Int) = (83617472958376066593578614403571854712586162516413254974488603688609476260713261794077779227862359708382599826861459569703168406981819 : Int) * 1 * 4339024490106140913182882557912895198007925045173056967600772628936444306209992906812437170088149014672576276046507151495587317017879528263489945600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogP6) / ((1 : Rat) - (q11EdgeS005G003082P02LogY ^ 2)))) = N3.frac (83617472958376066593578614403571854712586162516413254974488603688609476260713261794077779227862359708382599826861459569703168406981819) (2169512245053070456591441278956447599003962522586528483800386314468222153104996453406218585044074507336288138023253575747793658508939764131744972800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G003082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G003082P02LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G003082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1139574783255 : Int) * 549755813888 - (569787391627 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G003082P02LogUp - q11EdgeS005G003082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1139574783254 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (569787391627 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1139574783254 : Int) = (1 : Int) * 1099511627776 * (569787391627 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G003082P02LogUp - q11EdgeS005G003082P02LogDown) / q11EdgeS005G003082P02LogDown) = N3.frac (1) (1139574783254) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2169512245053070456591441278956447599003962522586528483800386314468222153104996453406218585044074507336288138023253575747793658508939764131744972800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (23864634695583775022505854068520923589043587748451813321804249459150443684154960987468404435484819580699169518255789333225730243598337405449194700800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((151478245503343733636746202028100596232342123353362054554370385316189692224029577858261172435656531247512782678460605093298787455192 : Int) * 2169512245053070456591441278956447599003962522586528483800386314468222153104996453406218585044074507336288138023253575747793658508939764131744972800000000000 - (83617472958376066593578614403571854712586162516413254974488603688609476260713261794077779227862359708382599826861459569703168406981819 : Int) * 4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625) * (23864634695583775022505854068520923589043587748451813321804249459150443684154960987468404435484819580699169518255789333225730243598337405449194700800000000000 : Int) = (854093540103108411946364764068196466657894518432728334469079278985626596983006895505892339133893115929240822973883128998019183076956832760653680676663161847 : Int) * 4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625 * 2169512245053070456591441278956447599003962522586528483800386314468222153104996453406218585044074507336288138023253575747793658508939764131744972800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogP6) / ((1 : Rat) - (q11EdgeS005G003082P02LogY ^ 2))))) = N3.frac (854093540103108411946364764068196466657894518432728334469079278985626596983006895505892339133893115929240822973883128998019183076956832760653680676663161847) (23864634695583775022505854068520923589043587748451813321804249459150443684154960987468404435484819580699169518255789333225730243598337405449194700800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G003082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23864634695583775022505854068520923589043587748451813321804249459150443684154960987468404435484819580699169518255789333225730243598337405449194700800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (233053073199060302954158731137899644424253786605974739470744623624516051603075790893246137065281441217765327326716692707282521910140013725089792000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((854093540103108411946364764068196466657894518432728334469079278985626596983006895505892339133893115929240822973883128998019183076956832760653680676663161847 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 23864634695583775022505854068520923589043587748451813321804249459150443684154960987468404435484819580699169518255789333225730243598337405449194700800000000000) * (233053073199060302954158731137899644424253786605974739470744623624516051603075790893246137065281441217765327326716692707282521910140013725089792000000000000000000000 : Int) = (169880837836328620911065083531024980649323565839455839817097346453170750864387489039615383427668430881235303881014245127853390558715889628844975027032629047460280639 : Int) * 23864634695583775022505854068520923589043587748451813321804249459150443684154960987468404435484819580699169518255789333225730243598337405449194700800000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogP6) / ((1 : Rat) - (q11EdgeS005G003082P02LogY ^ 2))))) + ((q11EdgeS005G003082P02LogK : Rat) * L2.lo)) = N3.frac (169880837836328620911065083531024980649323565839455839817097346453170750864387489039615383427668430881235303881014245127853390558715889628844975027032629047460280639) (233053073199060302954158731137899644424253786605974739470744623624516051603075790893246137065281441217765327326716692707282521910140013725089792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2169512245053070456591441278956447599003962522586528483800386314468222153104996453406218585044074507336288138023253575747793658508939764131744972800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4772926939116755004501170813704184717808717549690362664360849891830088736830992197493680887096963916139833903651157866645146048719667481089838940160000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((151478245503343733636746202028100596232342123353362054554370385316189692224029577858261172435656531247512782678460605093298787455192 : Int) * 2169512245053070456591441278956447599003962522586528483800386314468222153104996453406218585044074507336288138023253575747793658508939764131744972800000000000 + (83617472958376066593578614403571854712586162516413254974488603688609476260713261794077779227862359708382599826861459569703168406981819 : Int) * 4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625) * (4772926939116755004501170813704184717808717549690362664360849891830088736830992197493680887096963916139833903651157866645146048719667481089838940160000000000 : Int) = (170818708020621682389640869694656148024590649589921383054551234912197537718489128957408349522325761537742106823379220182320720054629556974237430076323352373 : Int) * 4232525857564552941984427084094402419438227820053652854248508622151469519641940224020546682376738852005789275154671712093535791015625 * 2169512245053070456591441278956447599003962522586528483800386314468222153104996453406218585044074507336288138023253575747793658508939764131744972800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogP6) / ((1 : Rat) - (q11EdgeS005G003082P02LogY ^ 2))))) = N3.frac (170818708020621682389640869694656148024590649589921383054551234912197537718489128957408349522325761537742106823379220182320720054629556974237430076323352373) (4772926939116755004501170813704184717808717549690362664360849891830088736830992197493680887096963916139833903651157866645146048719667481089838940160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4772926939116755004501170813704184717808717549690362664360849891830088736830992197493680887096963916139833903651157866645146048719667481089838940160000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1139574783254 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4772926939116755004501170813704184717808717549690362664360849891830088736830992197493680887096963916139833903651157866645146048719667481089838940160000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((170818708020621682389640869694656148024590649589921383054551234912197537718489128957408349522325761537742106823379220182320720054629556974237430076323352373 : Int) * 1139574783254 + (1 : Int) * 4772926939116755004501170813704184717808717549690362664360849891830088736830992197493680887096963916139833903651157866645146048719667481089838940160000000000) * (4772926939116755004501170813704184717808717549690362664360849891830088736830992197493680887096963916139833903651157866645146048719667481089838940160000000000 : Int) = (170818708024810022645370200430071272427978525468663249771068362791084183291615048821903112172678310777950606952261832417971580678130934900349645116323352373 : Int) * 4772926939116755004501170813704184717808717549690362664360849891830088736830992197493680887096963916139833903651157866645146048719667481089838940160000000000 * 1139574783254 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogP6) / ((1 : Rat) - (q11EdgeS005G003082P02LogY ^ 2))))) + ((q11EdgeS005G003082P02LogUp - q11EdgeS005G003082P02LogDown) / q11EdgeS005G003082P02LogDown)) = N3.frac (170818708024810022645370200430071272427978525468663249771068362791084183291615048821903112172678310777950606952261832417971580678130934900349645116323352373) (4772926939116755004501170813704184717808717549690362664360849891830088736830992197493680887096963916139833903651157866645146048719667481089838940160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G003082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4772926939116755004501170813704184717808717549690362664360849891830088736830992197493680887096963916139833903651157866645146048719667481089838940160000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (233053073199060302954158731137899644424253786605974739470744623624516051603075790893246137065281441217765327326716692707282521910140013725089792000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((170818708024810022645370200430071272427978525468663249771068362791084183291615048821903112172678310777950606952261832417971580678130934900349645116323352373 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4772926939116755004501170813704184717808717549690362664360849891830088736830992197493680887096963916139833903651157866645146048719667481089838940160000000000) * (233053073199060302954158731137899644424253786605974739470744623624516051603075790893246137065281441217765327326716692707282521910140013725089792000000000000000000000 : Int) = (169880837836533129712865385022995133681594112352923699562949945307841123254981948005072157503973639855336677086316108923483643389106061807305133964030206561361151681 : Int) * 4772926939116755004501170813704184717808717549690362664360849891830088736830992197493680887096963916139833903651157866645146048719667481089838940160000000000 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogP6) / ((1 : Rat) - (q11EdgeS005G003082P02LogY ^ 2))))) + ((q11EdgeS005G003082P02LogUp - q11EdgeS005G003082P02LogDown) / q11EdgeS005G003082P02LogDown)) + ((q11EdgeS005G003082P02LogK : Rat) * L2.hi)) = N3.frac (169880837836533129712865385022995133681594112352923699562949945307841123254981948005072157503973639855336677086316108923483643389106061807305133964030206561361151681) (233053073199060302954158731137899644424253786605974739470744623624516051603075790893246137065281441217765327326716692707282521910140013725089792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (233053073199060302954158731137899644424253786605974739470744623624516051603075790893246137065281441217765327326716692707282521910140013725089792000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (801473904520 : Int) * 233053073199060302954158731137899644424253786605974739470744623624516051603075790893246137065281441217765327326716692707282521910140013725089792000000000000000000000 ≤ (169880837836328620911065083531024980649323565839455839817097346453170750864387489039615383427668430881235303881014245127853390558715889628844975027032629047460280639 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (169880837836328620911065083531024980649323565839455839817097346453170750864387489039615383427668430881235303881014245127853390558715889628844975027032629047460280639 : Int) * 1099511627776 < ((801473904520 : Int)+1) * 233053073199060302954158731137899644424253786605974739470744623624516051603075790893246137065281441217765327326716692707282521910140013725089792000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogP6) / ((1 : Rat) - (q11EdgeS005G003082P02LogY ^ 2))))) + ((q11EdgeS005G003082P02LogK : Rat) * L2.lo))) = N3.frac (801473904520) 1099511627776 := root129_rdn_cert (801473904520 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (233053073199060302954158731137899644424253786605974739470744623624516051603075790893246137065281441217765327326716692707282521910140013725089792000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((801473904522 : Int)-1) * 233053073199060302954158731137899644424253786605974739470744623624516051603075790893246137065281441217765327326716692707282521910140013725089792000000000000000000000 < (169880837836533129712865385022995133681594112352923699562949945307841123254981948005072157503973639855336677086316108923483643389106061807305133964030206561361151681 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (169880837836533129712865385022995133681594112352923699562949945307841123254981948005072157503973639855336677086316108923483643389106061807305133964030206561361151681 : Int) * 1099511627776 ≤ (801473904522 : Int) * 233053073199060302954158731137899644424253786605974739470744623624516051603075790893246137065281441217765327326716692707282521910140013725089792000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogP6) / ((1 : Rat) - (q11EdgeS005G003082P02LogY ^ 2))))) + ((q11EdgeS005G003082P02LogUp - q11EdgeS005G003082P02LogDown) / q11EdgeS005G003082P02LogDown)) + ((q11EdgeS005G003082P02LogK : Rat) * L2.hi))) = N3.frac (801473904522) 1099511627776 := root129_rup_cert (801473904522 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G003082P02LogPositive.lo = N3.frac (100184238065) (137438953472) := by simp only [q11EdgeS005G003082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G003082P02LogPositive.hi = N3.frac (400736952261) (549755813888) := by simp only [q11EdgeS005G003082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (801473904520 : Int) * 137438953472 = (100184238065 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogP6) / ((1 : Rat) - (q11EdgeS005G003082P02LogY ^ 2))))) + ((q11EdgeS005G003082P02LogK : Rat) * L2.lo))) = q11EdgeS005G003082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (801473904522 : Int) * 549755813888 = (400736952261 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P02LogY * q11EdgeS005G003082P02LogP6) / ((1 : Rat) - (q11EdgeS005G003082P02LogY ^ 2))))) + ((q11EdgeS005G003082P02LogUp - q11EdgeS005G003082P02LogDown) / q11EdgeS005G003082P02LogDown)) + ((q11EdgeS005G003082P02LogK : Rat) * L2.hi))) = q11EdgeS005G003082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G003082P02LogValue : QI := ⟨((100184238065 : Rat) / 137438953472), ((400736952261 : Rat) / 549755813888)⟩
theorem q11EdgeS005G003082P02LogValue_exact : logI q11EdgeS005G003082P02LogArgument = q11EdgeS005G003082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082P02LogArgument q11EdgeS005G003082P02LogK q11EdgeS005G003082P02LogPositive q11EdgeS005G003082P02LogValue q11EdgeS005G003082P02LogK_exact q11EdgeS005G003082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P02LogArgument = N3.frac (139474063195764012336989946839818967455952201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 67285340335009982600929153190114580025000000 < (139474063195764012336989946839818967455952201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P02LogPositive.lo = N3.frac (100184238065) (137438953472) := by simp only [q11EdgeS005G003082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082P02LogPositive.hi = N3.frac (400736952261) (549755813888) := by simp only [q11EdgeS005G003082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082P02LogValue.lo = N3.frac (100184238065) (137438953472) := by simp only [q11EdgeS005G003082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082P02LogValue.hi = N3.frac (400736952261) (549755813888) := by simp only [q11EdgeS005G003082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (100184238065 : Int) * 137438953472 = (100184238065 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082P02LogPositive.lo = q11EdgeS005G003082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (400736952261 : Int) * 549755813888 = (400736952261 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082P02LogPositive.hi = q11EdgeS005G003082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082P02AtanMagnitude : Rat := ((7449562724523477285149 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082P02AtanReduced : Rat := ((7449562724523477285149 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082P02AtanRatio : Rat := ((2306384724943909140596 : Rat) / 59004509737770431855447)
def q11EdgeS005G003082P02AtanDown : Rat := ((21489008505 : Rat) / 549755813888)
def q11EdgeS005G003082P02AtanUp : Rat := ((42978017011 : Rat) / 1099511627776)
def q11EdgeS005G003082P02AtanIndex : Nat := 3
theorem q11EdgeS005G003082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082P02AtanArgument = q11EdgeS005G003082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082P02AtanArgument = N3.frac (7449562724523477285149) (9163955391050000000000) := by simp only [q11EdgeS005G003082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9163955391050000000000 ≤ (7449562724523477285149 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P02AtanMagnitude = N3.frac (7449562724523477285149) (9163955391050000000000) := by simp only [q11EdgeS005G003082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7449562724523477285149 : Int) * 9163955391050000000000 = (7449562724523477285149 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P02AtanArgument = q11EdgeS005G003082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082P02AtanMagnitude = q11EdgeS005G003082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G003082P02AtanMagnitude = N3.frac (7449562724523477285149) (9163955391050000000000) := by simp only [q11EdgeS005G003082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (7449562724523477285149 : Int) * 1 ≤ (1 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G003082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P02AtanReduced = N3.frac (7449562724523477285149) (9163955391050000000000) := by simp only [q11EdgeS005G003082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7449562724523477285149 : Int) * 9163955391050000000000 = (7449562724523477285149 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P02AtanMagnitude = q11EdgeS005G003082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P02AtanIndex_exact : atIdx q11EdgeS005G003082P02AtanReduced = q11EdgeS005G003082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G003082P02AtanReduced = N3.frac (7449562724523477285149) (9163955391050000000000) := by simp only [q11EdgeS005G003082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9163955391050000000000 ≤ (7449562724523477285149 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 9163955391050000000000 ≤ (7449562724523477285149 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 9163955391050000000000 ≤ (7449562724523477285149 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G003082P02AtanIndex]
theorem q11EdgeS005G003082P02AtanRatio_exact : (q11EdgeS005G003082P02AtanReduced - (q11EdgeS005G003082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082P02AtanReduced * ((q11EdgeS005G003082P02AtanIndex : Rat) / 4)) = q11EdgeS005G003082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G003082P02AtanReduced = N3.frac (7449562724523477285149) (9163955391050000000000) := by simp only [q11EdgeS005G003082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G003082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G003082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G003082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((7449562724523477285149 : Int) * 4 - (3 : Int) * 9163955391050000000000) * (9163955391050000000000 : Int) = (576596181235977285149 : Int) * 9163955391050000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082P02AtanReduced - ((q11EdgeS005G003082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (576596181235977285149) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36655821564200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7449562724523477285149 : Int) * (3 : Int) * (36655821564200000000000 : Int) = (22348688173570431855447 : Int) * 9163955391050000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P02AtanReduced * ((q11EdgeS005G003082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (22348688173570431855447) (36655821564200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (36655821564200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36655821564200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 36655821564200000000000 + (22348688173570431855447 : Int) * 1) * (36655821564200000000000 : Int) = (59004509737770431855447 : Int) * 1 * 36655821564200000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082P02AtanReduced * ((q11EdgeS005G003082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (59004509737770431855447) (36655821564200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (36655821564200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59004509737770431855447 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59004509737770431855447 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (576596181235977285149 : Int) * 36655821564200000000000 * (59004509737770431855447 : Int) = (2306384724943909140596 : Int) * 9163955391050000000000 * (59004509737770431855447 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082P02AtanReduced - ((q11EdgeS005G003082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P02AtanReduced * ((q11EdgeS005G003082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2306384724943909140596) (59004509737770431855447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082P02AtanRatio = N3.frac (2306384724943909140596) (59004509737770431855447) := by simp only [q11EdgeS005G003082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (59004509737770431855447 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (59004509737770431855447 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2306384724943909140596 : Int) * 59004509737770431855447 = (2306384724943909140596 : Int) * 59004509737770431855447 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082P02AtanReduced - ((q11EdgeS005G003082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P02AtanReduced * ((q11EdgeS005G003082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082P02AtanDown_exact : rdn q11EdgeS005G003082P02AtanRatio = q11EdgeS005G003082P02AtanDown := by
  have hBridge1 : q11EdgeS005G003082P02AtanRatio = N3.frac (2306384724943909140596) (59004509737770431855447) := by simp only [q11EdgeS005G003082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (59004509737770431855447 : Nat) := by decide +kernel
  have hInt3 : (42978017010 : Int) * 59004509737770431855447 ≤ (2306384724943909140596 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2306384724943909140596 : Int) * 1099511627776 < ((42978017010 : Int)+1) * 59004509737770431855447 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082P02AtanRatio) = N3.frac (42978017010) 1099511627776 := root129_rdn_cert (42978017010 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (42978017010 : Int) * 549755813888 = (21489008505 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082P02AtanRatio) = q11EdgeS005G003082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082P02AtanUp_exact : rup q11EdgeS005G003082P02AtanRatio = q11EdgeS005G003082P02AtanUp := by
  have hBridge1 : q11EdgeS005G003082P02AtanRatio = N3.frac (2306384724943909140596) (59004509737770431855447) := by simp only [q11EdgeS005G003082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (59004509737770431855447 : Nat) := by decide +kernel
  have hInt3 : ((42978017011 : Int)-1) * 59004509737770431855447 < (2306384724943909140596 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2306384724943909140596 : Int) * 1099511627776 ≤ (42978017011 : Int) * 59004509737770431855447 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082P02AtanRatio) = N3.frac (42978017011) 1099511627776 := root129_rup_cert (42978017011 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P02AtanUp = N3.frac (42978017011) (1099511627776) := by simp only [q11EdgeS005G003082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (42978017011 : Int) * 1099511627776 = (42978017011 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082P02AtanRatio) = q11EdgeS005G003082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082P02AtanH0 : Rat := ((194074285160180173500220343806915905135036912493220892816206680551780558999960177749342075332860302307220498714076999273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS005G003082P02AtanH1 : Rat := ((641876521924183948542436424207528188935806794799924838935735137524798926233697091036462675478997 : Rat) / (231 * 2 ^ 312))
def q11EdgeS005G003082P02AtanH2 : Rat := ((2123420698880483054733941739117333155395926116595459233672267143924149293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G003082P02AtanH3 : Rat := ((1003589823502700459867807270303316525368841896871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G003082P02AtanH4 : Rat := ((3320390006561478569426759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G003082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P02AtanP1 : Rat := ((461777486527962335025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G003082P02AtanP2 : Rat := ((213238447064082435819812721505050341750625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G003082P02AtanP3 : Rat := ((98468714116377936538687286151938307721050862189584221253140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G003082P02AtanP4 : Rat := ((45470635306301487192494631709761291611578952294191656623945417103673105989687890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G003082P02AtanP5 : Rat := ((20997315682573523505196508374209048312770796685534924578365269887406798991932441600065401055341806640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G003082P02AtanP6 : Rat := ((9696087659732967511420120744065472851048215822356956382721673739899206184921509601761486339137462675097277452236426025390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G003082P02AtanH6_exact : hsum (-q11EdgeS005G003082P02AtanDown ^ 2) 6 0 = q11EdgeS005G003082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489008505 : Int) * (21489008505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02AtanDown ^ 2) = (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) := pow_two q11EdgeS005G003082P02AtanDown
  have hBridge8 : (q11EdgeS005G003082P02AtanDown ^ 2) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P02AtanDown ^ 2)) = N3.frac (-461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082P02AtanH5_exact : hsum (-q11EdgeS005G003082P02AtanDown ^ 2) 5 1 = q11EdgeS005G003082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489008505 : Int) * (21489008505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02AtanDown ^ 2) = (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) := pow_two q11EdgeS005G003082P02AtanDown
  have hBridge8 : (q11EdgeS005G003082P02AtanDown ^ 2) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P02AtanDown ^ 2)) = N3.frac (-461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-461777486527962335025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH6)) = q11EdgeS005G003082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P02AtanDown ^ 2) 5 0 q11EdgeS005G003082P02AtanH6 q11EdgeS005G003082P02AtanH5 q11EdgeS005G003082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b111b43fd1cce249 : q11EdgeS005G003082P02AtanH4 = N3.frac (3320390006561478569426759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanH4_exact : hsum (-q11EdgeS005G003082P02AtanDown ^ 2) 4 2 = q11EdgeS005G003082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489008505 : Int) * (21489008505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02AtanDown ^ 2) = (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) := pow_two q11EdgeS005G003082P02AtanDown
  have hBridge8 : (q11EdgeS005G003082P02AtanDown ^ 2) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P02AtanDown ^ 2)) = N3.frac (-461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P02AtanH4 = N3.frac (3320390006561478569426759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b111b43fd1cce249
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-461777486527962335025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-461777486527962335025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH5) = N3.frac (-461777486527962335025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-461777486527962335025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320390006561478569426759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH5)) = N3.frac (3320390006561478569426759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320390006561478569426759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320390006561478569426759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH5)) = q11EdgeS005G003082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P02AtanDown ^ 2) 4 1 q11EdgeS005G003082P02AtanH5 q11EdgeS005G003082P02AtanH4 q11EdgeS005G003082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_70a31d857eb71c56 : q11EdgeS005G003082P02AtanH3 = N3.frac (1003589823502700459867807270303316525368841896871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanH3_exact : hsum (-q11EdgeS005G003082P02AtanDown ^ 2) 3 3 = q11EdgeS005G003082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489008505 : Int) * (21489008505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02AtanDown ^ 2) = (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) := pow_two q11EdgeS005G003082P02AtanDown
  have hBridge8 : (q11EdgeS005G003082P02AtanDown ^ 2) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P02AtanDown ^ 2)) = N3.frac (-461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P02AtanH3 = N3.frac (1003589823502700459867807270303316525368841896871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_70a31d857eb71c56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P02AtanH4 = N3.frac (3320390006561478569426759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b111b43fd1cce249
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-461777486527962335025 : Int) * (3320390006561478569426759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-170364594613613771032293169875435806373103775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH4) = N3.frac (-170364594613613771032293169875435806373103775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-170364594613613771032293169875435806373103775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003589823502700459867807270303316525368841896871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH4)) = N3.frac (1003589823502700459867807270303316525368841896871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003589823502700459867807270303316525368841896871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003589823502700459867807270303316525368841896871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH4)) = q11EdgeS005G003082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P02AtanDown ^ 2) 3 2 q11EdgeS005G003082P02AtanH4 q11EdgeS005G003082P02AtanH3 q11EdgeS005G003082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bece2f4e5bd659fe : q11EdgeS005G003082P02AtanH2 = N3.frac (2123420698880483054733941739117333155395926116595459233672267143924149293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanH2_exact : hsum (-q11EdgeS005G003082P02AtanDown ^ 2) 2 4 = q11EdgeS005G003082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489008505 : Int) * (21489008505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02AtanDown ^ 2) = (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) := pow_two q11EdgeS005G003082P02AtanDown
  have hBridge8 : (q11EdgeS005G003082P02AtanDown ^ 2) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P02AtanDown ^ 2)) = N3.frac (-461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P02AtanH2 = N3.frac (2123420698880483054733941739117333155395926116595459233672267143924149293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bece2f4e5bd659fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P02AtanH3 = N3.frac (1003589823502700459867807270303316525368841896871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_70a31d857eb71c56
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-461777486527962335025 : Int) * (1003589823502700459867807270303316525368841896871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-463435186202118359192613292798136791803089366603965063558063401206775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH3) = N3.frac (-463435186202118359192613292798136791803089366603965063558063401206775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-463435186202118359192613292798136791803089366603965063558063401206775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123420698880483054733941739117333155395926116595459233672267143924149293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH3)) = N3.frac (2123420698880483054733941739117333155395926116595459233672267143924149293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123420698880483054733941739117333155395926116595459233672267143924149293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123420698880483054733941739117333155395926116595459233672267143924149293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH3)) = q11EdgeS005G003082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P02AtanDown ^ 2) 2 3 q11EdgeS005G003082P02AtanH3 q11EdgeS005G003082P02AtanH2 q11EdgeS005G003082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_72a2d076e0ed793b : q11EdgeS005G003082P02AtanH1 = N3.frac (641876521924183948542436424207528188935806794799924838935735137524798926233697091036462675478997) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanH1_exact : hsum (-q11EdgeS005G003082P02AtanDown ^ 2) 1 5 = q11EdgeS005G003082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489008505 : Int) * (21489008505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02AtanDown ^ 2) = (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) := pow_two q11EdgeS005G003082P02AtanDown
  have hBridge8 : (q11EdgeS005G003082P02AtanDown ^ 2) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P02AtanDown ^ 2)) = N3.frac (-461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P02AtanH1 = N3.frac (641876521924183948542436424207528188935806794799924838935735137524798926233697091036462675478997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_72a2d076e0ed793b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P02AtanH2 = N3.frac (2123420698880483054733941739117333155395926116595459233672267143924149293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bece2f4e5bd659fe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-461777486527962335025 : Int) * (2123420698880483054733941739117333155395926116595459233672267143924149293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-196109574634095725980399450427469344845974938387375674966157025992700220420399800043796577465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH2) = N3.frac (-196109574634095725980399450427469344845974938387375674966157025992700220420399800043796577465) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-196109574634095725980399450427469344845974938387375674966157025992700220420399800043796577465 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641876521924183948542436424207528188935806794799924838935735137524798926233697091036462675478997 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH2)) = N3.frac (641876521924183948542436424207528188935806794799924838935735137524798926233697091036462675478997) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641876521924183948542436424207528188935806794799924838935735137524798926233697091036462675478997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641876521924183948542436424207528188935806794799924838935735137524798926233697091036462675478997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH2)) = q11EdgeS005G003082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P02AtanDown ^ 2) 1 4 q11EdgeS005G003082P02AtanH2 q11EdgeS005G003082P02AtanH1 q11EdgeS005G003082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e57851e851e8c3d8 : q11EdgeS005G003082P02AtanH0 = N3.frac (194074285160180173500220343806915905135036912493220892816206680551780558999960177749342075332860302307220498714076999273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanH0_exact : hsum (-q11EdgeS005G003082P02AtanDown ^ 2) 0 6 = q11EdgeS005G003082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489008505 : Int) * (21489008505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P02AtanDown ^ 2) = (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) := pow_two q11EdgeS005G003082P02AtanDown
  have hBridge8 : (q11EdgeS005G003082P02AtanDown ^ 2) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P02AtanDown ^ 2)) = N3.frac (-461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P02AtanH0 = N3.frac (194074285160180173500220343806915905135036912493220892816206680551780558999960177749342075332860302307220498714076999273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e57851e851e8c3d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P02AtanH1 = N3.frac (641876521924183948542436424207528188935806794799924838935735137524798926233697091036462675478997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_72a2d076e0ed793b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-461777486527962335025 : Int) * (641876521924183948542436424207528188935806794799924838935735137524798926233697091036462675478997 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-98801375651820057890765806591823696396042631632828363442509344342357889978076143707428771212561970674564022154989975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH1) = N3.frac (-98801375651820057890765806591823696396042631632828363442509344342357889978076143707428771212561970674564022154989975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-98801375651820057890765806591823696396042631632828363442509344342357889978076143707428771212561970674564022154989975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194074285160180173500220343806915905135036912493220892816206680551780558999960177749342075332860302307220498714076999273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH1)) = N3.frac (194074285160180173500220343806915905135036912493220892816206680551780558999960177749342075332860302307220498714076999273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194074285160180173500220343806915905135036912493220892816206680551780558999960177749342075332860302307220498714076999273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194074285160180173500220343806915905135036912493220892816206680551780558999960177749342075332860302307220498714076999273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P02AtanDown ^ 2)) * q11EdgeS005G003082P02AtanH1)) = q11EdgeS005G003082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P02AtanDown ^ 2) 0 5 q11EdgeS005G003082P02AtanH1 q11EdgeS005G003082P02AtanH0 q11EdgeS005G003082P02AtanH1_exact hBridge33
theorem q11EdgeS005G003082P02AtanP0_exact : (q11EdgeS005G003082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G003082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b226de7eb50a2719 : q11EdgeS005G003082P02AtanP1 = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanP1_exact : (q11EdgeS005G003082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G003082P02AtanP1 = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b226de7eb50a2719
  have hBridge2 : q11EdgeS005G003082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21489008505 : Int) * (21489008505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P02AtanDown ^ 2) = (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) := pow_two q11EdgeS005G003082P02AtanDown
  have hBridge10 : (q11EdgeS005G003082P02AtanDown ^ 2) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (461777486527962335025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P02AtanP0 * (q11EdgeS005G003082P02AtanDown ^ 2)) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (461777486527962335025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (461777486527962335025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P02AtanP0 * (q11EdgeS005G003082P02AtanDown ^ 2)) = q11EdgeS005G003082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P02AtanDown ^ 2) 0 q11EdgeS005G003082P02AtanP0 q11EdgeS005G003082P02AtanP1 q11EdgeS005G003082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_082244183f137537 : q11EdgeS005G003082P02AtanP2 = N3.frac (213238447064082435819812721505050341750625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanP2_exact : (q11EdgeS005G003082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G003082P02AtanP2 = N3.frac (213238447064082435819812721505050341750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_082244183f137537
  have hBridge2 : q11EdgeS005G003082P02AtanP1 = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b226de7eb50a2719
  have hBridge3 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21489008505 : Int) * (21489008505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P02AtanDown ^ 2) = (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) := pow_two q11EdgeS005G003082P02AtanDown
  have hBridge10 : (q11EdgeS005G003082P02AtanDown ^ 2) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (461777486527962335025 : Int) * (461777486527962335025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (213238447064082435819812721505050341750625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P02AtanP1 * (q11EdgeS005G003082P02AtanDown ^ 2)) = N3.frac (213238447064082435819812721505050341750625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213238447064082435819812721505050341750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (213238447064082435819812721505050341750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P02AtanP1 * (q11EdgeS005G003082P02AtanDown ^ 2)) = q11EdgeS005G003082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P02AtanDown ^ 2) 1 q11EdgeS005G003082P02AtanP1 q11EdgeS005G003082P02AtanP2 q11EdgeS005G003082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2fe7c1ce425457a0 : q11EdgeS005G003082P02AtanP3 = N3.frac (98468714116377936538687286151938307721050862189584221253140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanP3_exact : (q11EdgeS005G003082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G003082P02AtanP3 = N3.frac (98468714116377936538687286151938307721050862189584221253140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2fe7c1ce425457a0
  have hBridge2 : q11EdgeS005G003082P02AtanP2 = N3.frac (213238447064082435819812721505050341750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_082244183f137537
  have hBridge3 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21489008505 : Int) * (21489008505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P02AtanDown ^ 2) = (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) := pow_two q11EdgeS005G003082P02AtanDown
  have hBridge10 : (q11EdgeS005G003082P02AtanDown ^ 2) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213238447064082435819812721505050341750625 : Int) * (461777486527962335025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (98468714116377936538687286151938307721050862189584221253140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P02AtanP2 * (q11EdgeS005G003082P02AtanDown ^ 2)) = N3.frac (98468714116377936538687286151938307721050862189584221253140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98468714116377936538687286151938307721050862189584221253140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (98468714116377936538687286151938307721050862189584221253140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P02AtanP2 * (q11EdgeS005G003082P02AtanDown ^ 2)) = q11EdgeS005G003082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P02AtanDown ^ 2) 2 q11EdgeS005G003082P02AtanP2 q11EdgeS005G003082P02AtanP3 q11EdgeS005G003082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_63445d2d24a28cab : q11EdgeS005G003082P02AtanP4 = N3.frac (45470635306301487192494631709761291611578952294191656623945417103673105989687890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanP4_exact : (q11EdgeS005G003082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G003082P02AtanP4 = N3.frac (45470635306301487192494631709761291611578952294191656623945417103673105989687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_63445d2d24a28cab
  have hBridge2 : q11EdgeS005G003082P02AtanP3 = N3.frac (98468714116377936538687286151938307721050862189584221253140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2fe7c1ce425457a0
  have hBridge3 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21489008505 : Int) * (21489008505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P02AtanDown ^ 2) = (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) := pow_two q11EdgeS005G003082P02AtanDown
  have hBridge10 : (q11EdgeS005G003082P02AtanDown ^ 2) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98468714116377936538687286151938307721050862189584221253140625 : Int) * (461777486527962335025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (45470635306301487192494631709761291611578952294191656623945417103673105989687890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P02AtanP3 * (q11EdgeS005G003082P02AtanDown ^ 2)) = N3.frac (45470635306301487192494631709761291611578952294191656623945417103673105989687890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45470635306301487192494631709761291611578952294191656623945417103673105989687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (45470635306301487192494631709761291611578952294191656623945417103673105989687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P02AtanP3 * (q11EdgeS005G003082P02AtanDown ^ 2)) = q11EdgeS005G003082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P02AtanDown ^ 2) 3 q11EdgeS005G003082P02AtanP3 q11EdgeS005G003082P02AtanP4 q11EdgeS005G003082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_12ffacad15f57153 : q11EdgeS005G003082P02AtanP5 = N3.frac (20997315682573523505196508374209048312770796685534924578365269887406798991932441600065401055341806640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanP5_exact : (q11EdgeS005G003082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G003082P02AtanP5 = N3.frac (20997315682573523505196508374209048312770796685534924578365269887406798991932441600065401055341806640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_12ffacad15f57153
  have hBridge2 : q11EdgeS005G003082P02AtanP4 = N3.frac (45470635306301487192494631709761291611578952294191656623945417103673105989687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_63445d2d24a28cab
  have hBridge3 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21489008505 : Int) * (21489008505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P02AtanDown ^ 2) = (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) := pow_two q11EdgeS005G003082P02AtanDown
  have hBridge10 : (q11EdgeS005G003082P02AtanDown ^ 2) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45470635306301487192494631709761291611578952294191656623945417103673105989687890625 : Int) * (461777486527962335025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (20997315682573523505196508374209048312770796685534924578365269887406798991932441600065401055341806640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P02AtanP4 * (q11EdgeS005G003082P02AtanDown ^ 2)) = N3.frac (20997315682573523505196508374209048312770796685534924578365269887406798991932441600065401055341806640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20997315682573523505196508374209048312770796685534924578365269887406798991932441600065401055341806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (20997315682573523505196508374209048312770796685534924578365269887406798991932441600065401055341806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P02AtanP4 * (q11EdgeS005G003082P02AtanDown ^ 2)) = q11EdgeS005G003082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P02AtanDown ^ 2) 4 q11EdgeS005G003082P02AtanP4 q11EdgeS005G003082P02AtanP5 q11EdgeS005G003082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e8cfd1590b15d21 : q11EdgeS005G003082P02AtanP6 = N3.frac (9696087659732967511420120744065472851048215822356956382721673739899206184921509601761486339137462675097277452236426025390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanP6_exact : (q11EdgeS005G003082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G003082P02AtanP6 = N3.frac (9696087659732967511420120744065472851048215822356956382721673739899206184921509601761486339137462675097277452236426025390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e8cfd1590b15d21
  have hBridge2 : q11EdgeS005G003082P02AtanP5 = N3.frac (20997315682573523505196508374209048312770796685534924578365269887406798991932441600065401055341806640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_12ffacad15f57153
  have hBridge3 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21489008505 : Int) * (21489008505 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461777486527962335025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P02AtanDown ^ 2) = (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanDown) := pow_two q11EdgeS005G003082P02AtanDown
  have hBridge10 : (q11EdgeS005G003082P02AtanDown ^ 2) = N3.frac (461777486527962335025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20997315682573523505196508374209048312770796685534924578365269887406798991932441600065401055341806640625 : Int) * (461777486527962335025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9696087659732967511420120744065472851048215822356956382721673739899206184921509601761486339137462675097277452236426025390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P02AtanP5 * (q11EdgeS005G003082P02AtanDown ^ 2)) = N3.frac (9696087659732967511420120744065472851048215822356956382721673739899206184921509601761486339137462675097277452236426025390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9696087659732967511420120744065472851048215822356956382721673739899206184921509601761486339137462675097277452236426025390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9696087659732967511420120744065472851048215822356956382721673739899206184921509601761486339137462675097277452236426025390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P02AtanP5 * (q11EdgeS005G003082P02AtanDown ^ 2)) = q11EdgeS005G003082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P02AtanDown ^ 2) 5 q11EdgeS005G003082P02AtanP5 q11EdgeS005G003082P02AtanP6 q11EdgeS005G003082P02AtanP5_exact hBridge19
def q11EdgeS005G003082P02AtanSeries : QI := ⟨((16385790090625519228120973165515623097056514580601219205359533341901249376257453912903433165052961706084659797843082532288004849771669701203372618107036155 : Rat) / (1001 * 2 ^ 507)), ((16385790091006973154112885574618381173323622219821608982438621013343747719288913577858413463429374680547402497943666781826797656261789787496317334121635333 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS005G003082P02AtanShifted : QI := ⟨((136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103 : Rat) / (477313995361328125 * 2 ^ 507)), ((136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G003082P02AtanPositive : QI := ⟨((136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103 : Rat) / (477313995361328125 * 2 ^ 507)), ((136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G003082P02AtanValue : QI := ⟨((750493100047 : Rat) / 1099511627776), ((750493100049 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_58f600614d126a02 : q11EdgeS005G003082P02AtanSeries.lo = N3.frac (16385790090625519228120973165515623097056514580601219205359533341901249376257453912903433165052961706084659797843082532288004849771669701203372618107036155) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3e653267e18a5f1 : q11EdgeS005G003082P02AtanSeries.hi = N3.frac (16385790091006973154112885574618381173323622219821608982438621013343747719288913577858413463429374680547402497943666781826797656261789787496317334121635333) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanSeries_exact : atser q11EdgeS005G003082P02AtanRatio = q11EdgeS005G003082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082P02AtanRatio q11EdgeS005G003082P02AtanDown q11EdgeS005G003082P02AtanUp q11EdgeS005G003082P02AtanH0 q11EdgeS005G003082P02AtanP6 q11EdgeS005G003082P02AtanSeries
    q11EdgeS005G003082P02AtanDown_exact q11EdgeS005G003082P02AtanUp_exact q11EdgeS005G003082P02AtanH0_exact q11EdgeS005G003082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P02AtanDown = N3.frac (21489008505) (549755813888) := by simp only [q11EdgeS005G003082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P02AtanUp = N3.frac (42978017011) (1099511627776) := by simp only [q11EdgeS005G003082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P02AtanH0 = N3.frac (194074285160180173500220343806915905135036912493220892816206680551780558999960177749342075332860302307220498714076999273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e57851e851e8c3d8
  have hBridge7 : q11EdgeS005G003082P02AtanP6 = N3.frac (9696087659732967511420120744065472851048215822356956382721673739899206184921509601761486339137462675097277452236426025390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e8cfd1590b15d21
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (21489008505 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G003082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (21489008505 : Int) * (194074285160180173500220343806915905135036912493220892816206680551780558999960177749342075332860302307220498714076999273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (4170463964408907035678610587440839963266581386055764520571158760215030525243798554316923614982185742256732419777142200602375816865 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanH0) = N3.frac (4170463964408907035678610587440839963266581386055764520571158760215030525243798554316923614982185742256732419777142200602375816865) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21489008505 : Int) * (9696087659732967511420120744065472851048215822356956382721673739899206184921509601761486339137462675097277452236426025390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (208359310185227284881795659297349874373021707971704204854220082044529199550526922589691742923166249789285446873453290130422486572265625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanP6) = N3.frac (208359310185227284881795659297349874373021707971704204854220082044529199550526922589691742923166249789285446873453290130422486572265625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (208359310185227284881795659297349874373021707971704204854220082044529199550526922589691742923166249789285446873453290130422486572265625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (208359310185227284881795659297349874373021707971704204854220082044529199550526922589691742923166249789285446873453290130422486572265625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanP6) / (13 : Rat)) = N3.frac (208359310185227284881795659297349874373021707971704204854220082044529199550526922589691742923166249789285446873453290130422486572265625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((4170463964408907035678610587440839963266581386055764520571158760215030525243798554316923614982185742256732419777142200602375816865 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (208359310185227284881795659297349874373021707971704204854220082044529199550526922589691742923166249789285446873453290130422486572265625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (16385790090625519228120973165515623097056514580601219205359533341901249376257453912903433165052961706084659797843082532288004849771669701203372618107036155 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanH0) - ((q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanP6) / (13 : Rat))) = N3.frac (16385790090625519228120973165515623097056514580601219205359533341901249376257453912903433165052961706084659797843082532288004849771669701203372618107036155) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((4170463964408907035678610587440839963266581386055764520571158760215030525243798554316923614982185742256732419777142200602375816865 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (208359310185227284881795659297349874373021707971704204854220082044529199550526922589691742923166249789285446873453290130422486572265625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (16385790090625519260208306934040624968853046112393099858804876369543696923807346547760929895834107784897188208010684999837963668283476381288435550235942405 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanH0) + ((q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanP6) / (13 : Rat))) = N3.frac (16385790090625519260208306934040624968853046112393099858804876369543696923807346547760929895834107784897188208010684999837963668283476381288435550235942405) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((42978017011 : Int) * 549755813888 - (21489008505 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G003082P02AtanUp - q11EdgeS005G003082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((16385790090625519260208306934040624968853046112393099858804876369543696923807346547760929895834107784897188208010684999837963668283476381288435550235942405 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (16385790091006973154112885574618381173323622219821608982438621013343747719288913577858413463429374680547402497943666781826797656261789787496317334121635333 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanH0) + ((q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P02AtanUp - q11EdgeS005G003082P02AtanDown)) = N3.frac (16385790091006973154112885574618381173323622219821608982438621013343747719288913577858413463429374680547402497943666781826797656261789787496317334121635333) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G003082P02AtanSeries.lo = N3.frac (16385790090625519228120973165515623097056514580601219205359533341901249376257453912903433165052961706084659797843082532288004849771669701203372618107036155) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58f600614d126a02
  have hBridge52 : q11EdgeS005G003082P02AtanSeries.hi = N3.frac (16385790091006973154112885574618381173323622219821608982438621013343747719288913577858413463429374680547402497943666781826797656261789787496317334121635333) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3e653267e18a5f1
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (16385790090625519228120973165515623097056514580601219205359533341901249376257453912903433165052961706084659797843082532288004849771669701203372618107036155 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (16385790090625519228120973165515623097056514580601219205359533341901249376257453912903433165052961706084659797843082532288004849771669701203372618107036155 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanH0) - ((q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanP6) / (13 : Rat))) = q11EdgeS005G003082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (16385790091006973154112885574618381173323622219821608982438621013343747719288913577858413463429374680547402497943666781826797656261789787496317334121635333 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (16385790091006973154112885574618381173323622219821608982438621013343747719288913577858413463429374680547402497943666781826797656261789787496317334121635333 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanH0) + ((q11EdgeS005G003082P02AtanDown * q11EdgeS005G003082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P02AtanUp - q11EdgeS005G003082P02AtanDown)) = q11EdgeS005G003082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d10a4fa3e9125779 : q11EdgeS005G003082P02AtanShifted.lo = N3.frac (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb514e5af27806c3 : q11EdgeS005G003082P02AtanShifted.hi = N3.frac (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanShifted_exact : atanS q11EdgeS005G003082P02AtanReduced = q11EdgeS005G003082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082P02AtanReduced q11EdgeS005G003082P02AtanRatio q11EdgeS005G003082P02AtanIndex q11EdgeS005G003082P02AtanSeries q11EdgeS005G003082P02AtanShifted
    q11EdgeS005G003082P02AtanIndex_exact q11EdgeS005G003082P02AtanRatio_exact q11EdgeS005G003082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P02AtanSeries.lo = N3.frac (16385790090625519228120973165515623097056514580601219205359533341901249376257453912903433165052961706084659797843082532288004849771669701203372618107036155) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58f600614d126a02
  have hBridge9 : q11EdgeS005G003082P02AtanSeries.hi = N3.frac (16385790091006973154112885574618381173323622219821608982438621013343747719288913577858413463429374680547402497943666781826797656261789787496317334121635333) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3e653267e18a5f1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (16385790090625519228120973165515623097056514580601219205359533341901249376257453912903433165052961706084659797843082532288004849771669701203372618107036155 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G003082P02AtanSeries.lo) = N3.frac (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (16385790091006973154112885574618381173323622219821608982438621013343747719288913577858413463429374680547402497943666781826797656261789787496317334121635333 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G003082P02AtanSeries.hi) = N3.frac (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082P02AtanShifted.lo = N3.frac (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d10a4fa3e9125779
  have hBridge21 : q11EdgeS005G003082P02AtanShifted.hi = N3.frac (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb514e5af27806c3
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G003082P02AtanSeries.lo) = q11EdgeS005G003082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G003082P02AtanSeries.hi) = q11EdgeS005G003082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_073a4332fde205f2 : q11EdgeS005G003082P02AtanPositive.lo = N3.frac (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7d88879d6be092a : q11EdgeS005G003082P02AtanPositive.hi = N3.frac (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P02AtanPositive_exact : atanP q11EdgeS005G003082P02AtanMagnitude = q11EdgeS005G003082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082P02AtanMagnitude q11EdgeS005G003082P02AtanReduced q11EdgeS005G003082P02AtanShifted q11EdgeS005G003082P02AtanPositive
    q11EdgeS005G003082P02AtanReduced_exact q11EdgeS005G003082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P02AtanMagnitude = N3.frac (7449562724523477285149) (9163955391050000000000) := by simp only [q11EdgeS005G003082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (7449562724523477285149 : Int) * 1 ≤ (1 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G003082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P02AtanShifted.lo = N3.frac (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d10a4fa3e9125779
  have hBridge10 : q11EdgeS005G003082P02AtanShifted.hi = N3.frac (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb514e5af27806c3
  have hBridge11 : q11EdgeS005G003082P02AtanPositive.lo = N3.frac (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_073a4332fde205f2
  have hBridge12 : q11EdgeS005G003082P02AtanPositive.hi = N3.frac (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7d88879d6be092a
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G003082P02AtanShifted.lo = q11EdgeS005G003082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G003082P02AtanShifted.hi = q11EdgeS005G003082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G003082P02AtanValue_exact : atanI q11EdgeS005G003082P02AtanArgument = q11EdgeS005G003082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082P02AtanArgument q11EdgeS005G003082P02AtanMagnitude q11EdgeS005G003082P02AtanPositive q11EdgeS005G003082P02AtanValue
    q11EdgeS005G003082P02AtanMagnitude_exact q11EdgeS005G003082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P02AtanArgument = N3.frac (7449562724523477285149) (9163955391050000000000) := by simp only [q11EdgeS005G003082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9163955391050000000000 ≤ (7449562724523477285149 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P02AtanPositive.lo = N3.frac (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_073a4332fde205f2
  have hBridge10 : q11EdgeS005G003082P02AtanPositive.hi = N3.frac (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7d88879d6be092a
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (750493100047 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140594578306595798413969820122337700723346950831576678427884883737335423355141207191840041057913678553516867484501798559937223319045900299325751910479232196069056397180928 rfl
  have hInt13 : (136508233719689762139899814849885466314498374456538349029373931100169566563682526346831932060272035172643836477325926674124040924553474453882019384790525328360570012770103 : Int) * 1099511627776 < ((750493100047 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 59397120820847927897260824807131705488131240580112033380756147724104391720608257495547249128745871086866285030859995329236755794872024410536421924784767803930943602819071 rfl
  have hBridge14 : (rdn q11EdgeS005G003082P02AtanPositive.lo) = N3.frac (750493100047) 1099511627776 := root129_rdn_cert (750493100047 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((750493100049 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 140594595349493043895709691873097870859623662400703235238678782420896986623939772430219275087966404073136542296367363046347238852128466378932675445083603470290053907873791 rfl
  have hInt17 : (136508233719871653546155215221871509739957357691275514671756696671533923629063755185450402123215565787416073458951539742411996025353996353616141520268216207057553768636617 : Int) * 1099511627776 ≤ (750493100049 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59397103777950682415520953056371535351854529010985476569962249040542828451809692257168015098693145567246610218994430842826740261789458330929498390180396529709946092126208 rfl
  have hBridge18 : (rup q11EdgeS005G003082P02AtanPositive.hi) = N3.frac (750493100049) 1099511627776 := root129_rup_cert (750493100049 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082P02AtanValue.lo = N3.frac (750493100047) (1099511627776) := by simp only [q11EdgeS005G003082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082P02AtanValue.hi = N3.frac (750493100049) (1099511627776) := by simp only [q11EdgeS005G003082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (750493100047 : Int) * 1099511627776 = (750493100047 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082P02AtanPositive.lo) = q11EdgeS005G003082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (750493100049 : Int) * 1099511627776 = (750493100049 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082P02AtanPositive.hi) = q11EdgeS005G003082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082P02 : EV := ⟨⟨((203823915463 : Rat) / 1099511627776), ((203823915467 : Rat) / 1099511627776)⟩, ⟨((100184238065 : Rat) / 274877906944), ((400736952261 : Rat) / 1099511627776)⟩, ⟨((750493100047 : Rat) / 1099511627776), ((750493100049 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G003082P02AtU_exact : edge q11EdgeS005G003082P02U q11EdgeS005G003082Y = q11EdgeS005G003082P02 := by
  refine q11Edge082_exact q11EdgeS005G003082P02U q11EdgeS005G003082Y q11EdgeS005G003082P02LogArgument q11EdgeS005G003082P02AtanArgument q11EdgeS005G003082P02LogValue q11EdgeS005G003082P02AtanValue q11EdgeS005G003082P02
    q11EdgeS005G003082P02LogArgument_exact q11EdgeS005G003082P02AtanArgument_exact q11EdgeS005G003082P02LogValue_exact q11EdgeS005G003082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P02U = N3.frac (7449562724523477285149) (8202764188675058005000) := by simp only [q11EdgeS005G003082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (8202764188675058005000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 8202764188675058005000 ≤ (7449562724523477285149 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082P02LogValue.lo = N3.frac (100184238065) (137438953472) := by simp only [q11EdgeS005G003082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082P02LogValue.hi = N3.frac (400736952261) (549755813888) := by simp only [q11EdgeS005G003082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (100184238065 : Int) * (274877906944 : Int) = (100184238065 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.lo) = N3.frac (100184238065) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (400736952261 : Int) * (1099511627776 : Int) = (400736952261 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.hi) = N3.frac (400736952261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082P02AtanValue.lo = N3.frac (750493100047) (1099511627776) := by simp only [q11EdgeS005G003082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082P02AtanValue.hi = N3.frac (750493100049) (1099511627776) := by simp only [q11EdgeS005G003082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((100184238065 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-174693668879 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.lo) - (1 : Rat)) = N3.frac (-174693668879) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7449562724523477285149 : Int) * (-174693668879 : Int) * (2254758651338198252952192286720000 : Int) = (-1301391443891245433913497270177971 : Int) * 8202764188675058005000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1301391443891245433913497270177971) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (750493100047 : Int) * (14092241570863739080951201792 : Int) = (10746070765814894778717734375 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082P02AtanValue.lo) = N3.frac (10746070765814894778717734375) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1301391443891245433913497270177971 : Int) * 14092241570863739080951201792 + (10746070765814894778717734375 : Int) * 2254758651338198252952192286720000) * (2254758651338198252952192286720000 : Int) = (417979878639137730681340229822029 : Int) * 2254758651338198252952192286720000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P02AtanValue.lo)) = N3.frac (417979878639137730681340229822029) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((400736952261 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-698774675515 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.hi) - (1 : Rat)) = N3.frac (-698774675515) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1803806921070558602361753829376000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (7449562724523477285149 : Int) * (-698774675515 : Int) * (1803806921070558602361753829376000 : Int) = (-1041113155111506434585893120685347 : Int) * 8202764188675058005000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1041113155111506434585893120685347) (1803806921070558602361753829376000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (750493100049 : Int) * (14092241570863739080951201792 : Int) = (10746070765843532139314765625 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082P02AtanValue.hi) = N3.frac (10746070765843532139314765625) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1803806921070558602361753829376000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1803806921070558602361753829376000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1041113155111506434585893120685347 : Int) * 14092241570863739080951201792 + (10746070765843532139314765625 : Int) * 1803806921070558602361753829376000) * (1803806921070558602361753829376000 : Int) = (334383902916465679246396879314653 : Int) * 1803806921070558602361753829376000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P02AtanValue.hi)) = N3.frac (334383902916465679246396879314653) (1803806921070558602361753829376000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2254758651338198252952192286720000 : Nat) := by decide +kernel
  have hInt79 : (203823915463 : Int) * 2254758651338198252952192286720000 ≤ (417979878639137730681340229822029 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (417979878639137730681340229822029 : Int) * 1099511627776 < ((203823915463 : Int)+1) * 2254758651338198252952192286720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P02AtanValue.lo))) = N3.frac (203823915463) 1099511627776 := root129_rdn_cert (203823915463 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1803806921070558602361753829376000 : Nat) := by decide +kernel
  have hInt83 : ((203823915467 : Int)-1) * 1803806921070558602361753829376000 < (334383902916465679246396879314653 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (334383902916465679246396879314653 : Int) * 1099511627776 ≤ (203823915467 : Int) * 1803806921070558602361753829376000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P02AtanValue.hi))) = N3.frac (203823915467) 1099511627776 := root129_rup_cert (203823915467 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082P02.g.lo = N3.frac (203823915463) (1099511627776) := by simp only [q11EdgeS005G003082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (203823915463 : Int) * 1099511627776 = (203823915463 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P02AtanValue.lo))) = q11EdgeS005G003082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082P02.g.hi = N3.frac (203823915467) (1099511627776) := by simp only [q11EdgeS005G003082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (203823915467 : Int) * 1099511627776 = (203823915467 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P02AtanValue.hi))) = q11EdgeS005G003082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082P02.l.lo = N3.frac (100184238065) (274877906944) := by simp only [q11EdgeS005G003082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (100184238065 : Int) * 274877906944 = (100184238065 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.lo) = q11EdgeS005G003082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082P02.l.hi = N3.frac (400736952261) (1099511627776) := by simp only [q11EdgeS005G003082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (400736952261 : Int) * 1099511627776 = (400736952261 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P02LogValue.hi) = q11EdgeS005G003082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082P02.a.lo = N3.frac (750493100047) (1099511627776) := by simp only [q11EdgeS005G003082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (750493100047 : Int) * 1099511627776 = (750493100047 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082P02AtanValue.lo = q11EdgeS005G003082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082P02.a.hi = N3.frac (750493100049) (1099511627776) := by simp only [q11EdgeS005G003082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (750493100049 : Int) * 1099511627776 = (750493100049 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082P02AtanValue.hi = q11EdgeS005G003082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082P02_exact : edge (q11EdgeS005G003082X - pinnedEdge 2) q11EdgeS005G003082Y = q11EdgeS005G003082P02 := by
  rw [q11EdgeS005G003082P02U_exact]
  exact q11EdgeS005G003082P02AtU_exact

end Li2Lean.P0.Q11Data
end
