/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G015.Coordinates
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

def q11EdgeS005G015082P06U : Rat := ((-129648199926567471 : Rat) / 390560945858605000)
def q11EdgeS005G015082P06LogArgument : Rat := ((190887175266338019655296736315335841 : Rat) / 152537852429968186100652546025000000)
def q11EdgeS005G015082P06AtanArgument : Rat := ((-129648199926567471 : Rat) / 417227179750000000)
theorem q11EdgeS005G015082P06U_exact : q11EdgeS005G015082X - pinnedEdge 6 = q11EdgeS005G015082P06U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 32 - (32 : Int) * 390560945858605000) * (390560945858605000 : Int) = (-129648199926567471 : Int) * 390560945858605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X - pinnedEdge 6) = N3.frac (-129648199926567471) (390560945858605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082P06U = N3.frac (-129648199926567471) (390560945858605000) := by simp only [q11EdgeS005G015082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-129648199926567471 : Int) * 390560945858605000 = (-129648199926567471 : Int) * 390560945858605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X - pinnedEdge 6) = q11EdgeS005G015082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082P06LogArgument_exact : q11EdgeS005G015082P06U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082P06LogArgument := by
  have hBridge1 : q11EdgeS005G015082P06U = N3.frac (-129648199926567471) (390560945858605000) := by simp only [q11EdgeS005G015082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-129648199926567471 : Int) * (-129648199926567471 : Int) * (152537852429968186100652546025000000 : Int) = (16808655744199209592796736315335841 : Int) * 390560945858605000 * 390560945858605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P06U * q11EdgeS005G015082P06U) = N3.frac (16808655744199209592796736315335841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06U ^ 2) = (q11EdgeS005G015082P06U * q11EdgeS005G015082P06U) := pow_two q11EdgeS005G015082P06U
  have hBridge8 : (q11EdgeS005G015082P06U ^ 2) = N3.frac (16808655744199209592796736315335841) (152537852429968186100652546025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (83445435950000 : Int) * (83445435950000 : Int) * (6101514097198727444026101841 : Int) = (6963140780885552402500000000 : Int) * 78112189171721 * 78112189171721 := by decide +kernel
  have hBridge14 : (q11EdgeS005G015082Y * q11EdgeS005G015082Y) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G015082Y ^ 2) = (q11EdgeS005G015082Y * q11EdgeS005G015082Y) := pow_two q11EdgeS005G015082Y
  have hBridge16 : (q11EdgeS005G015082Y ^ 2) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := hBridge15.trans hBridge14
  have hInt17 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((16808655744199209592796736315335841 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 152537852429968186100652546025000000) * (152537852429968186100652546025000000 : Int) = (190887175266338019655296736315335841 : Int) * 152537852429968186100652546025000000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082P06U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (190887175266338019655296736315335841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082P06LogArgument = N3.frac (190887175266338019655296736315335841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (190887175266338019655296736315335841 : Int) * 152537852429968186100652546025000000 = (190887175266338019655296736315335841 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082P06U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082P06AtanArgument_exact : q11EdgeS005G015082P06U / q11EdgeS005G015082Y = q11EdgeS005G015082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G015082P06U = N3.frac (-129648199926567471) (390560945858605000) := by simp only [q11EdgeS005G015082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-129648199926567471 : Int) * 78112189171721 * (417227179750000000 : Int) = (-129648199926567471 : Int) * 390560945858605000 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P06U / q11EdgeS005G015082Y) = N3.frac (-129648199926567471) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082P06AtanArgument = N3.frac (-129648199926567471) (417227179750000000) := by simp only [q11EdgeS005G015082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-129648199926567471 : Int) * 417227179750000000 = (-129648199926567471 : Int) * 417227179750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P06U / q11EdgeS005G015082Y) = q11EdgeS005G015082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082P06LogK : Int := 0
def q11EdgeS005G015082P06LogDown : Rat := ((1375938270109 : Rat) / 1099511627776)
def q11EdgeS005G015082P06LogUp : Rat := ((687969135055 : Rat) / 549755813888)
def q11EdgeS005G015082P06LogY : Rat := ((276426642333 : Rat) / 2475449897885)
theorem q11EdgeS005G015082P06LogK_exact : logRed q11EdgeS005G015082P06LogArgument = q11EdgeS005G015082P06LogK := by
  have hBridge1 : q11EdgeS005G015082P06LogArgument = N3.frac (190887175266338019655296736315335841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (152537852429968186100652546025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (50785101061623044165415365642425761 : Int) * 190887175266338019655296736315335841 + (-63552910525729688393790274686902345 : Int) * 152537852429968186100652546025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082P06LogArgument.num = (190887175266338019655296736315335841 : Int) ∧ q11EdgeS005G015082P06LogArgument.den = (152537852429968186100652546025000000 : Nat) := N3.canonical hInt2 (50785101061623044165415365642425761) (-63552910525729688393790274686902345) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 117 ≤ 190887175266338019655296736315335841 := by decide +kernel
  have hInt6 : (190887175266338019655296736315335841 : Nat) < 2 ^ (117 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 190887175266338019655296736315335841 = 117 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 152537852429968186100652546025000000 := by decide +kernel
  have hInt9 : (152537852429968186100652546025000000 : Nat) < 2 ^ (116 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 152537852429968186100652546025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (305075704859936372201305092050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (190887175266338019655296736315335841 : Int) * 1 * (305075704859936372201305092050000000 : Int) = (190887175266338019655296736315335841 : Int) * 152537852429968186100652546025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P06LogArgument / pow2z (1 : Int)) = N3.frac (190887175266338019655296736315335841) (305075704859936372201305092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (305075704859936372201305092050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (190887175266338019655296736315335841 : Int) * 3 ≤ (4 : Int) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (305075704859936372201305092050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (190887175266338019655296736315335841 : Int) * 3 < (2 : Int) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G015082P06LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (117 : Int) - 116 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 190887175266338019655296736315335841 : Int) - (Nat.log2 152537852429968186100652546025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G015082P06LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G015082P06LogDown_exact : rdn (q11EdgeS005G015082P06LogArgument / pow2z q11EdgeS005G015082P06LogK) = q11EdgeS005G015082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P06LogArgument = N3.frac (190887175266338019655296736315335841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (190887175266338019655296736315335841 : Int) * 1 * (152537852429968186100652546025000000 : Int) = (190887175266338019655296736315335841 : Int) * 152537852429968186100652546025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P06LogArgument / pow2z q11EdgeS005G015082P06LogK) = N3.frac (190887175266338019655296736315335841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (152537852429968186100652546025000000 : Nat) := by decide +kernel
  have hInt17 : (1375938270109 : Int) * 152537852429968186100652546025000000 ≤ (190887175266338019655296736315335841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (190887175266338019655296736315335841 : Int) * 1099511627776 < ((1375938270109 : Int)+1) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082P06LogArgument / pow2z q11EdgeS005G015082P06LogK)) = N3.frac (1375938270109) 1099511627776 := root129_rdn_cert (1375938270109 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P06LogDown = N3.frac (1375938270109) (1099511627776) := by simp only [q11EdgeS005G015082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1375938270109 : Int) * 1099511627776 = (1375938270109 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082P06LogArgument / pow2z q11EdgeS005G015082P06LogK)) = q11EdgeS005G015082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P06LogUp_exact : rup (q11EdgeS005G015082P06LogArgument / pow2z q11EdgeS005G015082P06LogK) = q11EdgeS005G015082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G015082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P06LogArgument = N3.frac (190887175266338019655296736315335841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (190887175266338019655296736315335841 : Int) * 1 * (152537852429968186100652546025000000 : Int) = (190887175266338019655296736315335841 : Int) * 152537852429968186100652546025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P06LogArgument / pow2z q11EdgeS005G015082P06LogK) = N3.frac (190887175266338019655296736315335841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (152537852429968186100652546025000000 : Nat) := by decide +kernel
  have hInt17 : ((1375938270110 : Int)-1) * 152537852429968186100652546025000000 < (190887175266338019655296736315335841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (190887175266338019655296736315335841 : Int) * 1099511627776 ≤ (1375938270110 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082P06LogArgument / pow2z q11EdgeS005G015082P06LogK)) = N3.frac (1375938270110) 1099511627776 := root129_rup_cert (1375938270110 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P06LogUp = N3.frac (687969135055) (549755813888) := by simp only [q11EdgeS005G015082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1375938270110 : Int) * 549755813888 = (687969135055 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082P06LogArgument / pow2z q11EdgeS005G015082P06LogK)) = q11EdgeS005G015082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P06LogY_exact : logCoordinate q11EdgeS005G015082P06LogDown = q11EdgeS005G015082P06LogY := by
  have hBridge1 : q11EdgeS005G015082P06LogDown = N3.frac (1375938270109) (1099511627776) := by simp only [q11EdgeS005G015082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1375938270109 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (276426642333 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082P06LogDown - (1 : Rat)) = N3.frac (276426642333) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1375938270109 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2475449897885 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P06LogDown + (1 : Rat)) = N3.frac (2475449897885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (276426642333 : Int) * 1099511627776 * (2475449897885 : Int) = (276426642333 : Int) * 1099511627776 * (2475449897885 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082P06LogDown - (1 : Rat)) / (q11EdgeS005G015082P06LogDown + (1 : Rat))) = N3.frac (276426642333) (2475449897885) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082P06LogDown = ((q11EdgeS005G015082P06LogDown - (1 : Rat)) / (q11EdgeS005G015082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082P06LogDown = N3.frac (276426642333) (2475449897885) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (276426642333 : Int) * 2475449897885 = (276426642333 : Int) * 2475449897885 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082P06LogDown = q11EdgeS005G015082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082P06LogH0 : Rat := ((668108685869498740228021206667729680757875666266754407779674270584225355395130244507923215846578515386847188407198440165507068 : Rat) / 665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125)
def q11EdgeS005G015082P06LogH1 : Rat := ((109393128486646912365418060469206427921334598076929538328274595058062266413804992969132807248283400461 : Rat) / 325720510187501274329831063849873933692181614068831970803893565507304725518619697663080703696215234375)
def q11EdgeS005G015082P06LogH2 : Rat := ((3575478681867390670669994003275887910768054715430714278657087594024827799008 : Rat) / 17718035603089643718091684851237144249360902241046795578082744351891716453125)
def q11EdgeS005G015082P06LogH3 : Rat := ((417103218590680961433809705721717127203745854313447 : Rat) / 2891394086159684904750850469737987164019298076348125)
def q11EdgeS005G015082P06LogH4 : Rat := ((68094079363650892971351476 : Rat) / 606657367496946835819849275)
def q11EdgeS005G015082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P06LogP1 : Rat := ((76411688591496307682889 : Rat) / 6127852196938856927473225)
def q11EdgeS005G015082P06LogP2 : Rat := ((5838746153403806981501716415754892648183386321 : Rat) / 37550572547528375386374681425168664467783091900625)
def q11EdgeS005G015082P06LogP3 : Rat := ((446148452838688628318753757475996061377503922364086001251121048361369 : Rat) / 230104358481683684650541361704378496744946782351257085429646030544048265625)
def q11EdgeS005G015082P06LogP4 : Rat := ((34090956643887752328758437849081183624597426074825139247162126407345644304966966558729915041 : Rat) / 1410045498647191663765502440908545167498621705925679527289582534663656820426925098108574474875390625)
def q11EdgeS005G015082P06LogP5 : Rat := ((2604947562858953018203422096870511672647511968292055483892994518723078796357536318101506114635229391499766539433449 : Rat) / 8640550406668939450495681565285002885189442544227344042544126691126525360352315135946966266810630641148640605985016103515625)
def q11EdgeS005G015082P06LogP6 : Rat := ((199048441970355571172229318205390827039720442378601524119559239227175773722834199199213377502819118748386259171134665120851028120011554161 : Rat) / 52948015792267194263193720833385775388489307967366446644611663936268613074947297760912947967136925204946579186092364827743661454321952829570556640625)
theorem q11EdgeS005G015082P06LogH6_exact : hsum (q11EdgeS005G015082P06LogY ^ 2) 6 0 = q11EdgeS005G015082P06LogH6 := by
  have hBridge1 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge8 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082P06LogH5_exact : hsum (q11EdgeS005G015082P06LogY ^ 2) 5 1 = q11EdgeS005G015082P06LogH5 := by
  have hBridge1 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge8 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76411688591496307682889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6127852196938856927473225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH6)) = q11EdgeS005G015082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P06LogY ^ 2) 5 0 q11EdgeS005G015082P06LogH6 q11EdgeS005G015082P06LogH5 q11EdgeS005G015082P06LogH6_exact hBridge32
theorem q11EdgeS005G015082P06LogH4_exact : hsum (q11EdgeS005G015082P06LogY ^ 2) 4 2 = q11EdgeS005G015082P06LogH4 := by
  have hBridge1 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge8 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P06LogH4 = N3.frac (68094079363650892971351476) (606657367496946835819849275) := by simp only [q11EdgeS005G015082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67406374166327426202205475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76411688591496307682889 : Int) * (1 : Int) * (67406374166327426202205475 : Int) = (76411688591496307682889 : Int) * 6127852196938856927473225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH5) = N3.frac (76411688591496307682889) (67406374166327426202205475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67406374166327426202205475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (606657367496946835819849275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67406374166327426202205475 + (76411688591496307682889 : Int) * 9) * (606657367496946835819849275 : Int) = (68094079363650892971351476 : Int) * 9 * 67406374166327426202205475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH5)) = N3.frac (68094079363650892971351476) (606657367496946835819849275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (606657367496946835819849275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (606657367496946835819849275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68094079363650892971351476 : Int) * 606657367496946835819849275 = (68094079363650892971351476 : Int) * 606657367496946835819849275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH5)) = q11EdgeS005G015082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P06LogY ^ 2) 4 1 q11EdgeS005G015082P06LogH5 q11EdgeS005G015082P06LogH4 q11EdgeS005G015082P06LogH5_exact hBridge32
theorem q11EdgeS005G015082P06LogH3_exact : hsum (q11EdgeS005G015082P06LogY ^ 2) 3 3 = q11EdgeS005G015082P06LogH3 := by
  have hBridge1 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge8 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P06LogH3 = N3.frac (417103218590680961433809705721717127203745854313447) (2891394086159684904750850469737987164019298076348125) := by simp only [q11EdgeS005G015082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P06LogH4 = N3.frac (68094079363650892971351476) (606657367496946835819849275) := by simp only [q11EdgeS005G015082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (606657367496946835819849275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (413056298022812129250121495676855309145614010906875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76411688591496307682889 : Int) * (68094079363650892971351476 : Int) * (413056298022812129250121495676855309145614010906875 : Int) = (578131509695547454812601434980259722590263343796 : Int) * 6127852196938856927473225 * 606657367496946835819849275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH4) = N3.frac (578131509695547454812601434980259722590263343796) (413056298022812129250121495676855309145614010906875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (413056298022812129250121495676855309145614010906875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2891394086159684904750850469737987164019298076348125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 413056298022812129250121495676855309145614010906875 + (578131509695547454812601434980259722590263343796 : Int) * 7) * (2891394086159684904750850469737987164019298076348125 : Int) = (417103218590680961433809705721717127203745854313447 : Int) * 7 * 413056298022812129250121495676855309145614010906875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH4)) = N3.frac (417103218590680961433809705721717127203745854313447) (2891394086159684904750850469737987164019298076348125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2891394086159684904750850469737987164019298076348125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2891394086159684904750850469737987164019298076348125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (417103218590680961433809705721717127203745854313447 : Int) * 2891394086159684904750850469737987164019298076348125 = (417103218590680961433809705721717127203745854313447 : Int) * 2891394086159684904750850469737987164019298076348125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH4)) = q11EdgeS005G015082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P06LogY ^ 2) 3 2 q11EdgeS005G015082P06LogH4 q11EdgeS005G015082P06LogH3 q11EdgeS005G015082P06LogH4_exact hBridge32
theorem q11EdgeS005G015082P06LogH2_exact : hsum (q11EdgeS005G015082P06LogY ^ 2) 2 4 = q11EdgeS005G015082P06LogH2 := by
  have hBridge1 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge8 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P06LogH2 = N3.frac (3575478681867390670669994003275887910768054715430714278657087594024827799008) (17718035603089643718091684851237144249360902241046795578082744351891716453125) := by simp only [q11EdgeS005G015082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P06LogH3 = N3.frac (417103218590680961433809705721717127203745854313447) (2891394086159684904750850469737987164019298076348125) := by simp only [q11EdgeS005G015082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2891394086159684904750850469737987164019298076348125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17718035603089643718091684851237144249360902241046795578082744351891716453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76411688591496307682889 : Int) * (417103218590680961433809705721717127203745854313447 : Int) * (17718035603089643718091684851237144249360902241046795578082744351891716453125 : Int) = (31871561249461927051657033028459060895874267221355163040538723646484508383 : Int) * 6127852196938856927473225 * 2891394086159684904750850469737987164019298076348125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH3) = N3.frac (31871561249461927051657033028459060895874267221355163040538723646484508383) (17718035603089643718091684851237144249360902241046795578082744351891716453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17718035603089643718091684851237144249360902241046795578082744351891716453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17718035603089643718091684851237144249360902241046795578082744351891716453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17718035603089643718091684851237144249360902241046795578082744351891716453125 + (31871561249461927051657033028459060895874267221355163040538723646484508383 : Int) * 5) * (17718035603089643718091684851237144249360902241046795578082744351891716453125 : Int) = (3575478681867390670669994003275887910768054715430714278657087594024827799008 : Int) * 5 * 17718035603089643718091684851237144249360902241046795578082744351891716453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH3)) = N3.frac (3575478681867390670669994003275887910768054715430714278657087594024827799008) (17718035603089643718091684851237144249360902241046795578082744351891716453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17718035603089643718091684851237144249360902241046795578082744351891716453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17718035603089643718091684851237144249360902241046795578082744351891716453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3575478681867390670669994003275887910768054715430714278657087594024827799008 : Int) * 17718035603089643718091684851237144249360902241046795578082744351891716453125 = (3575478681867390670669994003275887910768054715430714278657087594024827799008 : Int) * 17718035603089643718091684851237144249360902241046795578082744351891716453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH3)) = q11EdgeS005G015082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P06LogY ^ 2) 2 3 q11EdgeS005G015082P06LogH3 q11EdgeS005G015082P06LogH2 q11EdgeS005G015082P06LogH3_exact hBridge32
theorem q11EdgeS005G015082P06LogH1_exact : hsum (q11EdgeS005G015082P06LogY ^ 2) 1 5 = q11EdgeS005G015082P06LogH1 := by
  have hBridge1 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge8 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P06LogH1 = N3.frac (109393128486646912365418060469206427921334598076929538328274595058062266413804992969132807248283400461) (325720510187501274329831063849873933692181614068831970803893565507304725518619697663080703696215234375) := by simp only [q11EdgeS005G015082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P06LogH2 = N3.frac (3575478681867390670669994003275887910768054715430714278657087594024827799008) (17718035603089643718091684851237144249360902241046795578082744351891716453125) := by simp only [q11EdgeS005G015082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17718035603089643718091684851237144249360902241046795578082744351891716453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (108573503395833758109943687949957977897393871356277323601297855169101575172873232554360234565405078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76411688591496307682889 : Int) * (3575478681867390670669994003275887910768054715430714278657087594024827799008 : Int) * (108573503395833758109943687949957977897393871356277323601297855169101575172873232554360234565405078125 : Int) = (273208363604384751824790839749483341313575573550738242325579962986897080310586804924190894292774112 : Int) * 6127852196938856927473225 * 17718035603089643718091684851237144249360902241046795578082744351891716453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH2) = N3.frac (273208363604384751824790839749483341313575573550738242325579962986897080310586804924190894292774112) (108573503395833758109943687949957977897393871356277323601297855169101575172873232554360234565405078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (108573503395833758109943687949957977897393871356277323601297855169101575172873232554360234565405078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (325720510187501274329831063849873933692181614068831970803893565507304725518619697663080703696215234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 108573503395833758109943687949957977897393871356277323601297855169101575172873232554360234565405078125 + (273208363604384751824790839749483341313575573550738242325579962986897080310586804924190894292774112 : Int) * 3) * (325720510187501274329831063849873933692181614068831970803893565507304725518619697663080703696215234375 : Int) = (109393128486646912365418060469206427921334598076929538328274595058062266413804992969132807248283400461 : Int) * 3 * 108573503395833758109943687949957977897393871356277323601297855169101575172873232554360234565405078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH2)) = N3.frac (109393128486646912365418060469206427921334598076929538328274595058062266413804992969132807248283400461) (325720510187501274329831063849873933692181614068831970803893565507304725518619697663080703696215234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (325720510187501274329831063849873933692181614068831970803893565507304725518619697663080703696215234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (325720510187501274329831063849873933692181614068831970803893565507304725518619697663080703696215234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (109393128486646912365418060469206427921334598076929538328274595058062266413804992969132807248283400461 : Int) * 325720510187501274329831063849873933692181614068831970803893565507304725518619697663080703696215234375 = (109393128486646912365418060469206427921334598076929538328274595058062266413804992969132807248283400461 : Int) * 325720510187501274329831063849873933692181614068831970803893565507304725518619697663080703696215234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH2)) = q11EdgeS005G015082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P06LogY ^ 2) 1 4 q11EdgeS005G015082P06LogH2 q11EdgeS005G015082P06LogH1 q11EdgeS005G015082P06LogH2_exact hBridge32
theorem q11EdgeS005G015082P06LogH0_exact : hsum (q11EdgeS005G015082P06LogY ^ 2) 0 6 = q11EdgeS005G015082P06LogH0 := by
  have hBridge1 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge8 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P06LogH0 = N3.frac (668108685869498740228021206667729680757875666266754407779674270584225355395130244507923215846578515386847188407198440165507068) (665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125) := by simp only [q11EdgeS005G015082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P06LogH1 = N3.frac (109393128486646912365418060469206427921334598076929538328274595058062266413804992969132807248283400461) (325720510187501274329831063849873933692181614068831970803893565507304725518619697663080703696215234375) := by simp only [q11EdgeS005G015082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (325720510187501274329831063849873933692181614068831970803893565507304725518619697663080703696215234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76411688591496307682889 : Int) * (109393128486646912365418060469206427921334598076929538328274595058062266413804992969132807248283400461 : Int) * (665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125 : Int) = (2786304555990402539853726140784458598288590361248916503776515367482902648001979040006813302159956018401861746352200194803943 : Int) * 6127852196938856927473225 * 325720510187501274329831063849873933692181614068831970803893565507304725518619697663080703696215234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH1) = N3.frac (2786304555990402539853726140784458598288590361248916503776515367482902648001979040006813302159956018401861746352200194803943) (665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125 + (2786304555990402539853726140784458598288590361248916503776515367482902648001979040006813302159956018401861746352200194803943 : Int) * 1) * (665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125 : Int) = (668108685869498740228021206667729680757875666266754407779674270584225355395130244507923215846578515386847188407198440165507068 : Int) * 1 * 665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH1)) = N3.frac (668108685869498740228021206667729680757875666266754407779674270584225355395130244507923215846578515386847188407198440165507068) (665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (668108685869498740228021206667729680757875666266754407779674270584225355395130244507923215846578515386847188407198440165507068 : Int) * 665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125 = (668108685869498740228021206667729680757875666266754407779674270584225355395130244507923215846578515386847188407198440165507068 : Int) * 665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P06LogY ^ 2) * q11EdgeS005G015082P06LogH1)) = q11EdgeS005G015082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P06LogY ^ 2) 0 5 q11EdgeS005G015082P06LogH1 q11EdgeS005G015082P06LogH0 q11EdgeS005G015082P06LogH1_exact hBridge32
theorem q11EdgeS005G015082P06LogP0_exact : (q11EdgeS005G015082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P06LogP0 := by
  have hBridge1 : q11EdgeS005G015082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082P06LogP1_exact : (q11EdgeS005G015082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P06LogP1 := by
  have hBridge1 : q11EdgeS005G015082P06LogP1 = N3.frac (76411688591496307682889) (6127852196938856927473225) := by simp only [q11EdgeS005G015082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge10 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (76411688591496307682889 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 1 * 6127852196938856927473225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P06LogP0 * (q11EdgeS005G015082P06LogY ^ 2)) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (76411688591496307682889 : Int) * 6127852196938856927473225 = (76411688591496307682889 : Int) * 6127852196938856927473225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P06LogP0 * (q11EdgeS005G015082P06LogY ^ 2)) = q11EdgeS005G015082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P06LogY ^ 2) 0 q11EdgeS005G015082P06LogP0 q11EdgeS005G015082P06LogP1 q11EdgeS005G015082P06LogP0_exact hBridge19
theorem q11EdgeS005G015082P06LogP2_exact : (q11EdgeS005G015082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P06LogP2 := by
  have hBridge1 : q11EdgeS005G015082P06LogP2 = N3.frac (5838746153403806981501716415754892648183386321) (37550572547528375386374681425168664467783091900625) := by simp only [q11EdgeS005G015082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P06LogP1 = N3.frac (76411688591496307682889) (6127852196938856927473225) := by simp only [q11EdgeS005G015082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge10 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge9.trans hBridge8
  have hInt11 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37550572547528375386374681425168664467783091900625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (76411688591496307682889 : Int) * (76411688591496307682889 : Int) * (37550572547528375386374681425168664467783091900625 : Int) = (5838746153403806981501716415754892648183386321 : Int) * 6127852196938856927473225 * 6127852196938856927473225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P06LogP1 * (q11EdgeS005G015082P06LogY ^ 2)) = N3.frac (5838746153403806981501716415754892648183386321) (37550572547528375386374681425168664467783091900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37550572547528375386374681425168664467783091900625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37550572547528375386374681425168664467783091900625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5838746153403806981501716415754892648183386321 : Int) * 37550572547528375386374681425168664467783091900625 = (5838746153403806981501716415754892648183386321 : Int) * 37550572547528375386374681425168664467783091900625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P06LogP1 * (q11EdgeS005G015082P06LogY ^ 2)) = q11EdgeS005G015082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P06LogY ^ 2) 1 q11EdgeS005G015082P06LogP1 q11EdgeS005G015082P06LogP2 q11EdgeS005G015082P06LogP1_exact hBridge19
theorem q11EdgeS005G015082P06LogP3_exact : (q11EdgeS005G015082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P06LogP3 := by
  have hBridge1 : q11EdgeS005G015082P06LogP3 = N3.frac (446148452838688628318753757475996061377503922364086001251121048361369) (230104358481683684650541361704378496744946782351257085429646030544048265625) := by simp only [q11EdgeS005G015082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P06LogP2 = N3.frac (5838746153403806981501716415754892648183386321) (37550572547528375386374681425168664467783091900625) := by simp only [q11EdgeS005G015082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge10 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge9.trans hBridge8
  have hInt11 : (37550572547528375386374681425168664467783091900625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (230104358481683684650541361704378496744946782351257085429646030544048265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5838746153403806981501716415754892648183386321 : Int) * (76411688591496307682889 : Int) * (230104358481683684650541361704378496744946782351257085429646030544048265625 : Int) = (446148452838688628318753757475996061377503922364086001251121048361369 : Int) * 37550572547528375386374681425168664467783091900625 * 6127852196938856927473225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P06LogP2 * (q11EdgeS005G015082P06LogY ^ 2)) = N3.frac (446148452838688628318753757475996061377503922364086001251121048361369) (230104358481683684650541361704378496744946782351257085429646030544048265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230104358481683684650541361704378496744946782351257085429646030544048265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (230104358481683684650541361704378496744946782351257085429646030544048265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (446148452838688628318753757475996061377503922364086001251121048361369 : Int) * 230104358481683684650541361704378496744946782351257085429646030544048265625 = (446148452838688628318753757475996061377503922364086001251121048361369 : Int) * 230104358481683684650541361704378496744946782351257085429646030544048265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P06LogP2 * (q11EdgeS005G015082P06LogY ^ 2)) = q11EdgeS005G015082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P06LogY ^ 2) 2 q11EdgeS005G015082P06LogP2 q11EdgeS005G015082P06LogP3 q11EdgeS005G015082P06LogP2_exact hBridge19
theorem q11EdgeS005G015082P06LogP4_exact : (q11EdgeS005G015082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P06LogP4 := by
  have hBridge1 : q11EdgeS005G015082P06LogP4 = N3.frac (34090956643887752328758437849081183624597426074825139247162126407345644304966966558729915041) (1410045498647191663765502440908545167498621705925679527289582534663656820426925098108574474875390625) := by simp only [q11EdgeS005G015082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P06LogP3 = N3.frac (446148452838688628318753757475996061377503922364086001251121048361369) (230104358481683684650541361704378496744946782351257085429646030544048265625) := by simp only [q11EdgeS005G015082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge10 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge9.trans hBridge8
  have hInt11 : (230104358481683684650541361704378496744946782351257085429646030544048265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1410045498647191663765502440908545167498621705925679527289582534663656820426925098108574474875390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (446148452838688628318753757475996061377503922364086001251121048361369 : Int) * (76411688591496307682889 : Int) * (1410045498647191663765502440908545167498621705925679527289582534663656820426925098108574474875390625 : Int) = (34090956643887752328758437849081183624597426074825139247162126407345644304966966558729915041 : Int) * 230104358481683684650541361704378496744946782351257085429646030544048265625 * 6127852196938856927473225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P06LogP3 * (q11EdgeS005G015082P06LogY ^ 2)) = N3.frac (34090956643887752328758437849081183624597426074825139247162126407345644304966966558729915041) (1410045498647191663765502440908545167498621705925679527289582534663656820426925098108574474875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1410045498647191663765502440908545167498621705925679527289582534663656820426925098108574474875390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1410045498647191663765502440908545167498621705925679527289582534663656820426925098108574474875390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34090956643887752328758437849081183624597426074825139247162126407345644304966966558729915041 : Int) * 1410045498647191663765502440908545167498621705925679527289582534663656820426925098108574474875390625 = (34090956643887752328758437849081183624597426074825139247162126407345644304966966558729915041 : Int) * 1410045498647191663765502440908545167498621705925679527289582534663656820426925098108574474875390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P06LogP3 * (q11EdgeS005G015082P06LogY ^ 2)) = q11EdgeS005G015082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P06LogY ^ 2) 3 q11EdgeS005G015082P06LogP3 q11EdgeS005G015082P06LogP4 q11EdgeS005G015082P06LogP3_exact hBridge19
theorem q11EdgeS005G015082P06LogP5_exact : (q11EdgeS005G015082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P06LogP5 := by
  have hBridge1 : q11EdgeS005G015082P06LogP5 = N3.frac (2604947562858953018203422096870511672647511968292055483892994518723078796357536318101506114635229391499766539433449) (8640550406668939450495681565285002885189442544227344042544126691126525360352315135946966266810630641148640605985016103515625) := by simp only [q11EdgeS005G015082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P06LogP4 = N3.frac (34090956643887752328758437849081183624597426074825139247162126407345644304966966558729915041) (1410045498647191663765502440908545167498621705925679527289582534663656820426925098108574474875390625) := by simp only [q11EdgeS005G015082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge10 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge9.trans hBridge8
  have hInt11 : (1410045498647191663765502440908545167498621705925679527289582534663656820426925098108574474875390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8640550406668939450495681565285002885189442544227344042544126691126525360352315135946966266810630641148640605985016103515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34090956643887752328758437849081183624597426074825139247162126407345644304966966558729915041 : Int) * (76411688591496307682889 : Int) * (8640550406668939450495681565285002885189442544227344042544126691126525360352315135946966266810630641148640605985016103515625 : Int) = (2604947562858953018203422096870511672647511968292055483892994518723078796357536318101506114635229391499766539433449 : Int) * 1410045498647191663765502440908545167498621705925679527289582534663656820426925098108574474875390625 * 6127852196938856927473225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P06LogP4 * (q11EdgeS005G015082P06LogY ^ 2)) = N3.frac (2604947562858953018203422096870511672647511968292055483892994518723078796357536318101506114635229391499766539433449) (8640550406668939450495681565285002885189442544227344042544126691126525360352315135946966266810630641148640605985016103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8640550406668939450495681565285002885189442544227344042544126691126525360352315135946966266810630641148640605985016103515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8640550406668939450495681565285002885189442544227344042544126691126525360352315135946966266810630641148640605985016103515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2604947562858953018203422096870511672647511968292055483892994518723078796357536318101506114635229391499766539433449 : Int) * 8640550406668939450495681565285002885189442544227344042544126691126525360352315135946966266810630641148640605985016103515625 = (2604947562858953018203422096870511672647511968292055483892994518723078796357536318101506114635229391499766539433449 : Int) * 8640550406668939450495681565285002885189442544227344042544126691126525360352315135946966266810630641148640605985016103515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P06LogP4 * (q11EdgeS005G015082P06LogY ^ 2)) = q11EdgeS005G015082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P06LogY ^ 2) 4 q11EdgeS005G015082P06LogP4 q11EdgeS005G015082P06LogP5 q11EdgeS005G015082P06LogP4_exact hBridge19
theorem q11EdgeS005G015082P06LogP6_exact : (q11EdgeS005G015082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P06LogP6 := by
  have hBridge1 : q11EdgeS005G015082P06LogP6 = N3.frac (199048441970355571172229318205390827039720442378601524119559239227175773722834199199213377502819118748386259171134665120851028120011554161) (52948015792267194263193720833385775388489307967366446644611663936268613074947297760912947967136925204946579186092364827743661454321952829570556640625) := by simp only [q11EdgeS005G015082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P06LogP5 = N3.frac (2604947562858953018203422096870511672647511968292055483892994518723078796357536318101506114635229391499766539433449) (8640550406668939450495681565285002885189442544227344042544126691126525360352315135946966266810630641148640605985016103515625) := by simp only [q11EdgeS005G015082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge10 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge9.trans hBridge8
  have hInt11 : (8640550406668939450495681565285002885189442544227344042544126691126525360352315135946966266810630641148640605985016103515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52948015792267194263193720833385775388489307967366446644611663936268613074947297760912947967136925204946579186092364827743661454321952829570556640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2604947562858953018203422096870511672647511968292055483892994518723078796357536318101506114635229391499766539433449 : Int) * (76411688591496307682889 : Int) * (52948015792267194263193720833385775388489307967366446644611663936268613074947297760912947967136925204946579186092364827743661454321952829570556640625 : Int) = (199048441970355571172229318205390827039720442378601524119559239227175773722834199199213377502819118748386259171134665120851028120011554161 : Int) * 8640550406668939450495681565285002885189442544227344042544126691126525360352315135946966266810630641148640605985016103515625 * 6127852196938856927473225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P06LogP5 * (q11EdgeS005G015082P06LogY ^ 2)) = N3.frac (199048441970355571172229318205390827039720442378601524119559239227175773722834199199213377502819118748386259171134665120851028120011554161) (52948015792267194263193720833385775388489307967366446644611663936268613074947297760912947967136925204946579186092364827743661454321952829570556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52948015792267194263193720833385775388489307967366446644611663936268613074947297760912947967136925204946579186092364827743661454321952829570556640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (52948015792267194263193720833385775388489307967366446644611663936268613074947297760912947967136925204946579186092364827743661454321952829570556640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (199048441970355571172229318205390827039720442378601524119559239227175773722834199199213377502819118748386259171134665120851028120011554161 : Int) * 52948015792267194263193720833385775388489307967366446644611663936268613074947297760912947967136925204946579186092364827743661454321952829570556640625 = (199048441970355571172229318205390827039720442378601524119559239227175773722834199199213377502819118748386259171134665120851028120011554161 : Int) * 52948015792267194263193720833385775388489307967366446644611663936268613074947297760912947967136925204946579186092364827743661454321952829570556640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P06LogP5 * (q11EdgeS005G015082P06LogY ^ 2)) = q11EdgeS005G015082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P06LogY ^ 2) 5 q11EdgeS005G015082P06LogP5 q11EdgeS005G015082P06LogP6 q11EdgeS005G015082P06LogP5_exact hBridge19
def q11EdgeS005G015082P06LogPositive : QI := ⟨((30823402511 : Rat) / 137438953472), ((61646805023 : Rat) / 274877906944)⟩
theorem q11EdgeS005G015082P06LogPositive_exact : logPos q11EdgeS005G015082P06LogArgument q11EdgeS005G015082P06LogK = q11EdgeS005G015082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082P06LogArgument q11EdgeS005G015082P06LogK q11EdgeS005G015082P06LogDown q11EdgeS005G015082P06LogUp q11EdgeS005G015082P06LogY q11EdgeS005G015082P06LogH0 q11EdgeS005G015082P06LogP6 q11EdgeS005G015082P06LogPositive
    q11EdgeS005G015082P06LogDown_exact q11EdgeS005G015082P06LogUp_exact q11EdgeS005G015082P06LogY_exact q11EdgeS005G015082P06LogH0_exact q11EdgeS005G015082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P06LogDown = N3.frac (1375938270109) (1099511627776) := by simp only [q11EdgeS005G015082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P06LogUp = N3.frac (687969135055) (549755813888) := by simp only [q11EdgeS005G015082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P06LogY = N3.frac (276426642333) (2475449897885) := by simp only [q11EdgeS005G015082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082P06LogH0 = N3.frac (668108685869498740228021206667729680757875666266754407779674270584225355395130244507923215846578515386847188407198440165507068) (665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125) := by simp only [q11EdgeS005G015082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P06LogP6 = N3.frac (199048441970355571172229318205390827039720442378601524119559239227175773722834199199213377502819118748386259171134665120851028120011554161) (52948015792267194263193720833385775388489307967366446644611663936268613074947297760912947967136925204946579186092364827743661454321952829570556640625) := by simp only [q11EdgeS005G015082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1375938270109 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2475449897885 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2475449897885 ≤ (276426642333 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G015082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (276426642333 : Int) * (668108685869498740228021206667729680757875666266754407779674270584225355395130244507923215846578515386847188407198440165507068 : Int) * (1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625 : Int) = (184683040748418579379005296959879587235985569172004194048063252262028325267679479988542528371449317074642144882363307182186123609619509644 : Int) * 2475449897885 * 665322381313508337688167480526945222159587075905505491275897755216742452747128265467916402544418559368445326660846239970703125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogH0) = N3.frac (184683040748418579379005296959879587235985569172004194048063252262028325267679479988542528371449317074642144882363307182186123609619509644) (1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (184683040748418579379005296959879587235985569172004194048063252262028325267679479988542528371449317074642144882363307182186123609619509644 : Int) * (1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625 : Int) = (369366081496837158758010593919759174471971138344008388096126504524056650535358959977085056742898634149284289764726614364372247219239019288 : Int) * 1 * 1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogH0)) = N3.frac (369366081496837158758010593919759174471971138344008388096126504524056650535358959977085056742898634149284289764726614364372247219239019288) (1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (52948015792267194263193720833385775388489307967366446644611663936268613074947297760912947967136925204946579186092364827743661454321952829570556640625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (131070160286181193411458354050978014784247403612231587258779244376516075384308864094008646189623419834397892143092410925016212362057288723874221244437764892578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (276426642333 : Int) * (199048441970355571172229318205390827039720442378601524119559239227175773722834199199213377502819118748386259171134665120851028120011554161 : Int) * (131070160286181193411458354050978014784247403612231587258779244376516075384308864094008646189623419834397892143092410925016212362057288723874221244437764892578125 : Int) = (55022292475480385261259759285818015578587867909698219280526074551456100936604429057101431317920689237454423084831083113139217370705759281890204897613 : Int) * 2475449897885 * 52948015792267194263193720833385775388489307967366446644611663936268613074947297760912947967136925204946579186092364827743661454321952829570556640625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogP6) = N3.frac (55022292475480385261259759285818015578587867909698219280526074551456100936604429057101431317920689237454423084831083113139217370705759281890204897613) (131070160286181193411458354050978014784247403612231587258779244376516075384308864094008646189623419834397892143092410925016212362057288723874221244437764892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2475449897885 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (276426642333 : Int) * (276426642333 : Int) * (6127852196938856927473225 : Int) = (76411688591496307682889 : Int) * 2475449897885 * 2475449897885 := by decide +kernel
  have hBridge36 : (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) = N3.frac (76411688591496307682889) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G015082P06LogY ^ 2) = (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogY) := pow_two q11EdgeS005G015082P06LogY
  have hBridge38 : (q11EdgeS005G015082P06LogY ^ 2) = N3.frac (76411688591496307682889) (6127852196938856927473225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6127852196938856927473225 - (76411688591496307682889 : Int) * 1) * (6127852196938856927473225 : Int) = (6051440508347360619790336 : Int) * 1 * 6127852196938856927473225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G015082P06LogY ^ 2)) = N3.frac (6051440508347360619790336) (6127852196938856927473225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (131070160286181193411458354050978014784247403612231587258779244376516075384308864094008646189623419834397892143092410925016212362057288723874221244437764892578125 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6127852196938856927473225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (129435771604869936996247043202655889493584335029707011061268966855601395530222411367996859786639827996790214626223049478551112853229638206658312771993600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6051440508347360619790336 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (55022292475480385261259759285818015578587867909698219280526074551456100936604429057101431317920689237454423084831083113139217370705759281890204897613 : Int) * 6127852196938856927473225 * (129435771604869936996247043202655889493584335029707011061268966855601395530222411367996859786639827996790214626223049478551112853229638206658312771993600000000000 : Int) = (55022292475480385261259759285818015578587867909698219280526074551456100936604429057101431317920689237454423084831083113139217370705759281890204897613 : Int) * 131070160286181193411458354050978014784247403612231587258779244376516075384308864094008646189623419834397892143092410925016212362057288723874221244437764892578125 * (6051440508347360619790336 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogP6) / ((1 : Rat) - (q11EdgeS005G015082P06LogY ^ 2))) = N3.frac (55022292475480385261259759285818015578587867909698219280526074551456100936604429057101431317920689237454423084831083113139217370705759281890204897613) (129435771604869936996247043202655889493584335029707011061268966855601395530222411367996859786639827996790214626223049478551112853229638206658312771993600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (129435771604869936996247043202655889493584335029707011061268966855601395530222411367996859786639827996790214626223049478551112853229638206658312771993600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (64717885802434968498123521601327944746792167514853505530634483427800697765111205683998429893319913998395107313111524739275556426614819103329156385996800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (55022292475480385261259759285818015578587867909698219280526074551456100936604429057101431317920689237454423084831083113139217370705759281890204897613 : Int) * (64717885802434968498123521601327944746792167514853505530634483427800697765111205683998429893319913998395107313111524739275556426614819103329156385996800000000000 : Int) = (55022292475480385261259759285818015578587867909698219280526074551456100936604429057101431317920689237454423084831083113139217370705759281890204897613 : Int) * 1 * 129435771604869936996247043202655889493584335029707011061268966855601395530222411367996859786639827996790214626223049478551112853229638206658312771993600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogP6) / ((1 : Rat) - (q11EdgeS005G015082P06LogY ^ 2)))) = N3.frac (55022292475480385261259759285818015578587867909698219280526074551456100936604429057101431317920689237454423084831083113139217370705759281890204897613) (64717885802434968498123521601327944746792167514853505530634483427800697765111205683998429893319913998395107313111524739275556426614819103329156385996800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G015082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G015082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G015082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G015082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((687969135055 : Int) * 1099511627776 - (1375938270109 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G015082P06LogUp - q11EdgeS005G015082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1375938270109 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1375938270109 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1375938270109 : Int) = (1 : Int) * 1099511627776 * (1375938270109 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G015082P06LogUp - q11EdgeS005G015082P06LogDown) / q11EdgeS005G015082P06LogDown) = N3.frac (1) (1375938270109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (64717885802434968498123521601327944746792167514853505530634483427800697765111205683998429893319913998395107313111524739275556426614819103329156385996800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4983277206787492574355511163302251745502996898643719925858855223940653727913562837667879101785633377876423263109587404924217844849341070956345041721753600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((369366081496837158758010593919759174471971138344008388096126504524056650535358959977085056742898634149284289764726614364372247219239019288 : Int) * 64717885802434968498123521601327944746792167514853505530634483427800697765111205683998429893319913998395107313111524739275556426614819103329156385996800000000000 - (55022292475480385261259759285818015578587867909698219280526074551456100936604429057101431317920689237454423084831083113139217370705759281890204897613 : Int) * 1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625) * (4983277206787492574355511163302251745502996898643719925858855223940653727913562837667879101785633377876423263109587404924217844849341070956345041721753600000000000 : Int) = (1117598433985509727172448705801601645445502963357190773419690285912316803791834856391199994371505832862102086483006953386926225790473763804642115100843008632884183 : Int) * 1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625 * 64717885802434968498123521601327944746792167514853505530634483427800697765111205683998429893319913998395107313111524739275556426614819103329156385996800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogP6) / ((1 : Rat) - (q11EdgeS005G015082P06LogY ^ 2))))) = N3.frac (1117598433985509727172448705801601645445502963357190773419690285912316803791834856391199994371505832862102086483006953386926225790473763804642115100843008632884183) (4983277206787492574355511163302251745502996898643719925858855223940653727913562837667879101785633377876423263109587404924217844849341070956345041721753600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G015082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4983277206787492574355511163302251745502996898643719925858855223940653727913562837667879101785633377876423263109587404924217844849341070956345041721753600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4983277206787492574355511163302251745502996898643719925858855223940653727913562837667879101785633377876423263109587404924217844849341070956345041721753600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1117598433985509727172448705801601645445502963357190773419690285912316803791834856391199994371505832862102086483006953386926225790473763804642115100843008632884183 : Int) * 1 + (0 : Int) * 4983277206787492574355511163302251745502996898643719925858855223940653727913562837667879101785633377876423263109587404924217844849341070956345041721753600000000000) * (4983277206787492574355511163302251745502996898643719925858855223940653727913562837667879101785633377876423263109587404924217844849341070956345041721753600000000000 : Int) = (1117598433985509727172448705801601645445502963357190773419690285912316803791834856391199994371505832862102086483006953386926225790473763804642115100843008632884183 : Int) * 4983277206787492574355511163302251745502996898643719925858855223940653727913562837667879101785633377876423263109587404924217844849341070956345041721753600000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogP6) / ((1 : Rat) - (q11EdgeS005G015082P06LogY ^ 2))))) + ((q11EdgeS005G015082P06LogK : Rat) * L2.lo)) = N3.frac (1117598433985509727172448705801601645445502963357190773419690285912316803791834856391199994371505832862102086483006953386926225790473763804642115100843008632884183) (4983277206787492574355511163302251745502996898643719925858855223940653727913562837667879101785633377876423263109587404924217844849341070956345041721753600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (64717885802434968498123521601327944746792167514853505530634483427800697765111205683998429893319913998395107313111524739275556426614819103329156385996800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((369366081496837158758010593919759174471971138344008388096126504524056650535358959977085056742898634149284289764726614364372247219239019288 : Int) * 64717885802434968498123521601327944746792167514853505530634483427800697765111205683998429893319913998395107313111524739275556426614819103329156385996800000000000 + (55022292475480385261259759285818015578587867909698219280526074551456100936604429057101431317920689237454423084831083113139217370705759281890204897613 : Int) * 1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625) * (996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000 : Int) = (223519686798796632042734537026367129675103787551258661015556762336303563854551819187087415289259890657012374525114986908398042517979440655946160406050820037423317 : Int) * 1646972220883129246701270286643204276185938466224049312288227856512985830695223102479550830422297476965316793973797292763163256172900390625 * 64717885802434968498123521601327944746792167514853505530634483427800697765111205683998429893319913998395107313111524739275556426614819103329156385996800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogP6) / ((1 : Rat) - (q11EdgeS005G015082P06LogY ^ 2))))) = N3.frac (223519686798796632042734537026367129675103787551258661015556762336303563854551819187087415289259890657012374525114986908398042517979440655946160406050820037423317) (996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1375938270109 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((223519686798796632042734537026367129675103787551258661015556762336303563854551819187087415289259890657012374525114986908398042517979440655946160406050820037423317 : Int) * 1375938270109 + (1 : Int) * 996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000) * (996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000 : Int) = (223519686799520978085728562329685972223613392209113735045892833238572412962470611352683306608921799375136755661268520241533098313522595718604359681488900037423317 : Int) * 996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000 * 1375938270109 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogP6) / ((1 : Rat) - (q11EdgeS005G015082P06LogY ^ 2))))) + ((q11EdgeS005G015082P06LogUp - q11EdgeS005G015082P06LogDown) / q11EdgeS005G015082P06LogDown)) = N3.frac (223519686799520978085728562329685972223613392209113735045892833238572412962470611352683306608921799375136755661268520241533098313522595718604359681488900037423317) (996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G015082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((223519686799520978085728562329685972223613392209113735045892833238572412962470611352683306608921799375136755661268520241533098313522595718604359681488900037423317 : Int) * 1 + (0 : Int) * 996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000) * (996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000 : Int) = (223519686799520978085728562329685972223613392209113735045892833238572412962470611352683306608921799375136755661268520241533098313522595718604359681488900037423317 : Int) * 996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogP6) / ((1 : Rat) - (q11EdgeS005G015082P06LogY ^ 2))))) + ((q11EdgeS005G015082P06LogUp - q11EdgeS005G015082P06LogDown) / q11EdgeS005G015082P06LogDown)) + ((q11EdgeS005G015082P06LogK : Rat) * L2.hi)) = N3.frac (223519686799520978085728562329685972223613392209113735045892833238572412962470611352683306608921799375136755661268520241533098313522595718604359681488900037423317) (996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4983277206787492574355511163302251745502996898643719925858855223940653727913562837667879101785633377876423263109587404924217844849341070956345041721753600000000000 : Nat) := by decide +kernel
  have hInt113 : (246587220088 : Int) * 4983277206787492574355511163302251745502996898643719925858855223940653727913562837667879101785633377876423263109587404924217844849341070956345041721753600000000000 ≤ (1117598433985509727172448705801601645445502963357190773419690285912316803791834856391199994371505832862102086483006953386926225790473763804642115100843008632884183 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1117598433985509727172448705801601645445502963357190773419690285912316803791834856391199994371505832862102086483006953386926225790473763804642115100843008632884183 : Int) * 1099511627776 < ((246587220088 : Int)+1) * 4983277206787492574355511163302251745502996898643719925858855223940653727913562837667879101785633377876423263109587404924217844849341070956345041721753600000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogP6) / ((1 : Rat) - (q11EdgeS005G015082P06LogY ^ 2))))) + ((q11EdgeS005G015082P06LogK : Rat) * L2.lo))) = N3.frac (246587220088) 1099511627776 := root129_rdn_cert (246587220088 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000 : Nat) := by decide +kernel
  have hInt117 : ((246587220092 : Int)-1) * 996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000 < (223519686799520978085728562329685972223613392209113735045892833238572412962470611352683306608921799375136755661268520241533098313522595718604359681488900037423317 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (223519686799520978085728562329685972223613392209113735045892833238572412962470611352683306608921799375136755661268520241533098313522595718604359681488900037423317 : Int) * 1099511627776 ≤ (246587220092 : Int) * 996655441357498514871102232660450349100599379728743985171771044788130745582712567533575820357126675575284652621917480984843568969868214191269008344350720000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogP6) / ((1 : Rat) - (q11EdgeS005G015082P06LogY ^ 2))))) + ((q11EdgeS005G015082P06LogUp - q11EdgeS005G015082P06LogDown) / q11EdgeS005G015082P06LogDown)) + ((q11EdgeS005G015082P06LogK : Rat) * L2.hi))) = N3.frac (246587220092) 1099511627776 := root129_rup_cert (246587220092 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G015082P06LogPositive.lo = N3.frac (30823402511) (137438953472) := by simp only [q11EdgeS005G015082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G015082P06LogPositive.hi = N3.frac (61646805023) (274877906944) := by simp only [q11EdgeS005G015082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (246587220088 : Int) * 137438953472 = (30823402511 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogP6) / ((1 : Rat) - (q11EdgeS005G015082P06LogY ^ 2))))) + ((q11EdgeS005G015082P06LogK : Rat) * L2.lo))) = q11EdgeS005G015082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (246587220092 : Int) * 274877906944 = (61646805023 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082P06LogY * q11EdgeS005G015082P06LogP6) / ((1 : Rat) - (q11EdgeS005G015082P06LogY ^ 2))))) + ((q11EdgeS005G015082P06LogUp - q11EdgeS005G015082P06LogDown) / q11EdgeS005G015082P06LogDown)) + ((q11EdgeS005G015082P06LogK : Rat) * L2.hi))) = q11EdgeS005G015082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G015082P06LogValue : QI := ⟨((30823402511 : Rat) / 137438953472), ((61646805023 : Rat) / 274877906944)⟩
theorem q11EdgeS005G015082P06LogValue_exact : logI q11EdgeS005G015082P06LogArgument = q11EdgeS005G015082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082P06LogArgument q11EdgeS005G015082P06LogK q11EdgeS005G015082P06LogPositive q11EdgeS005G015082P06LogValue q11EdgeS005G015082P06LogK_exact q11EdgeS005G015082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P06LogArgument = N3.frac (190887175266338019655296736315335841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (152537852429968186100652546025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 152537852429968186100652546025000000 < (190887175266338019655296736315335841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P06LogPositive.lo = N3.frac (30823402511) (137438953472) := by simp only [q11EdgeS005G015082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082P06LogPositive.hi = N3.frac (61646805023) (274877906944) := by simp only [q11EdgeS005G015082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082P06LogValue.lo = N3.frac (30823402511) (137438953472) := by simp only [q11EdgeS005G015082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082P06LogValue.hi = N3.frac (61646805023) (274877906944) := by simp only [q11EdgeS005G015082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (30823402511 : Int) * 137438953472 = (30823402511 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082P06LogPositive.lo = q11EdgeS005G015082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (61646805023 : Int) * 274877906944 = (61646805023 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082P06LogPositive.hi = q11EdgeS005G015082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082P06AtanMagnitude : Rat := ((129648199926567471 : Rat) / 417227179750000000)
def q11EdgeS005G015082P06AtanReduced : Rat := ((129648199926567471 : Rat) / 417227179750000000)
def q11EdgeS005G015082P06AtanRatio : Rat := ((101365619956269884 : Rat) / 1798556918926567471)
def q11EdgeS005G015082P06AtanDown : Rat := ((61967834671 : Rat) / 1099511627776)
def q11EdgeS005G015082P06AtanUp : Rat := ((3872989667 : Rat) / 68719476736)
def q11EdgeS005G015082P06AtanIndex : Nat := 1
theorem q11EdgeS005G015082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082P06AtanArgument = q11EdgeS005G015082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082P06AtanArgument = N3.frac (-129648199926567471) (417227179750000000) := by simp only [q11EdgeS005G015082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-129648199926567471 : Int) * 1 < (0 : Int) * 417227179750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G015082P06AtanArgument) = N3.frac (129648199926567471) (417227179750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-129648199926567471) (417227179750000000))
  have hBridge8 : q11EdgeS005G015082P06AtanMagnitude = N3.frac (129648199926567471) (417227179750000000) := by simp only [q11EdgeS005G015082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (129648199926567471 : Int) * 417227179750000000 = (129648199926567471 : Int) * 417227179750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G015082P06AtanArgument) = q11EdgeS005G015082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G015082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082P06AtanMagnitude = q11EdgeS005G015082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G015082P06AtanMagnitude = N3.frac (129648199926567471) (417227179750000000) := by simp only [q11EdgeS005G015082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (129648199926567471 : Int) * 1 ≤ (1 : Int) * 417227179750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082P06AtanReduced = N3.frac (129648199926567471) (417227179750000000) := by simp only [q11EdgeS005G015082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (129648199926567471 : Int) * 417227179750000000 = (129648199926567471 : Int) * 417227179750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P06AtanMagnitude = q11EdgeS005G015082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082P06AtanIndex_exact : atIdx q11EdgeS005G015082P06AtanReduced = q11EdgeS005G015082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G015082P06AtanReduced = N3.frac (129648199926567471) (417227179750000000) := by simp only [q11EdgeS005G015082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 417227179750000000 ≤ (129648199926567471 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (129648199926567471 : Int) * 8 < (3 : Int) * 417227179750000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G015082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G015082P06AtanIndex]
theorem q11EdgeS005G015082P06AtanRatio_exact : (q11EdgeS005G015082P06AtanReduced - (q11EdgeS005G015082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082P06AtanReduced * ((q11EdgeS005G015082P06AtanIndex : Rat) / 4)) = q11EdgeS005G015082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G015082P06AtanReduced = N3.frac (129648199926567471) (417227179750000000) := by simp only [q11EdgeS005G015082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G015082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G015082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G015082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((129648199926567471 : Int) * 4 - (1 : Int) * 417227179750000000) * (417227179750000000 : Int) = (25341404989067471 : Int) * 417227179750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082P06AtanReduced - ((q11EdgeS005G015082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (25341404989067471) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1668908719000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (129648199926567471 : Int) * (1 : Int) * (1668908719000000000 : Int) = (129648199926567471 : Int) * 417227179750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P06AtanReduced * ((q11EdgeS005G015082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (129648199926567471) (1668908719000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1668908719000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1668908719000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1668908719000000000 + (129648199926567471 : Int) * 1) * (1668908719000000000 : Int) = (1798556918926567471 : Int) * 1 * 1668908719000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082P06AtanReduced * ((q11EdgeS005G015082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1798556918926567471) (1668908719000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1668908719000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1798556918926567471 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1798556918926567471 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (25341404989067471 : Int) * 1668908719000000000 * (1798556918926567471 : Int) = (101365619956269884 : Int) * 417227179750000000 * (1798556918926567471 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082P06AtanReduced - ((q11EdgeS005G015082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P06AtanReduced * ((q11EdgeS005G015082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (101365619956269884) (1798556918926567471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082P06AtanRatio = N3.frac (101365619956269884) (1798556918926567471) := by simp only [q11EdgeS005G015082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1798556918926567471 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1798556918926567471 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (101365619956269884 : Int) * 1798556918926567471 = (101365619956269884 : Int) * 1798556918926567471 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082P06AtanReduced - ((q11EdgeS005G015082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P06AtanReduced * ((q11EdgeS005G015082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082P06AtanDown_exact : rdn q11EdgeS005G015082P06AtanRatio = q11EdgeS005G015082P06AtanDown := by
  have hBridge1 : q11EdgeS005G015082P06AtanRatio = N3.frac (101365619956269884) (1798556918926567471) := by simp only [q11EdgeS005G015082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1798556918926567471 : Nat) := by decide +kernel
  have hInt3 : (61967834671 : Int) * 1798556918926567471 ≤ (101365619956269884 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (101365619956269884 : Int) * 1099511627776 < ((61967834671 : Int)+1) * 1798556918926567471 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082P06AtanRatio) = N3.frac (61967834671) 1099511627776 := root129_rdn_cert (61967834671 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (61967834671 : Int) * 1099511627776 = (61967834671 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082P06AtanRatio) = q11EdgeS005G015082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082P06AtanUp_exact : rup q11EdgeS005G015082P06AtanRatio = q11EdgeS005G015082P06AtanUp := by
  have hBridge1 : q11EdgeS005G015082P06AtanRatio = N3.frac (101365619956269884) (1798556918926567471) := by simp only [q11EdgeS005G015082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1798556918926567471 : Nat) := by decide +kernel
  have hInt3 : ((61967834672 : Int)-1) * 1798556918926567471 < (101365619956269884 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (101365619956269884 : Int) * 1099511627776 ≤ (61967834672 : Int) * 1798556918926567471 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082P06AtanRatio) = N3.frac (61967834672) 1099511627776 := root129_rup_cert (61967834672 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P06AtanUp = N3.frac (3872989667) (68719476736) := by simp only [q11EdgeS005G015082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (61967834672 : Int) * 68719476736 = (3872989667 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082P06AtanRatio) = q11EdgeS005G015082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082P06AtanH0 : Rat := ((8938040281084001423055148818935079272289628278057396747189100993369963482468472046959318597747172190840617645481001338133093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G015082P06AtanH1 : Rat := ((2462373860470010344727911679025090984823417075585955947424575011071683138702401405616923416521108667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G015082P06AtanH2 : Rat := ((1221653829859607251593535334801732804019315374924974375148384900034043232293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G015082P06AtanH3 : Rat := ((144332134721541499992728507928368335205795004797695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G015082P06AtanH4 : Rat := ((13263623902956609414663767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G015082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P06AtanP1 : Rat := ((3840012533812389678241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G015082P06AtanP2 : Rat := ((14745696259836249181910531778218515508854081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G015082P06AtanP3 : Rat := ((56623658457561672826215326517294472355610688894623808250209751521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G015082P06AtanP4 : Rat := ((217435558187348747948279190523800797316334689742941776883158033258581793951905750354561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G015082P06AtanP5 : Rat := ((834955268735912357317222609937046636989384440219759366414351557455490485071835320936852706072312482456807201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G015082P06AtanP6 : Rat := ((3206238697118595561401704605671743725099265205088682395598031462708954135984020177555937003039873877491778367506543692200561813441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G015082P06AtanH6_exact : hsum (-q11EdgeS005G015082P06AtanDown ^ 2) 6 0 = q11EdgeS005G015082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61967834671 : Int) * (61967834671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06AtanDown ^ 2) = (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) := pow_two q11EdgeS005G015082P06AtanDown
  have hBridge8 : (q11EdgeS005G015082P06AtanDown ^ 2) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P06AtanDown ^ 2)) = N3.frac (-3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082P06AtanH5_exact : hsum (-q11EdgeS005G015082P06AtanDown ^ 2) 5 1 = q11EdgeS005G015082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61967834671 : Int) * (61967834671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06AtanDown ^ 2) = (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) := pow_two q11EdgeS005G015082P06AtanDown
  have hBridge8 : (q11EdgeS005G015082P06AtanDown ^ 2) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P06AtanDown ^ 2)) = N3.frac (-3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3840012533812389678241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH6)) = q11EdgeS005G015082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P06AtanDown ^ 2) 5 0 q11EdgeS005G015082P06AtanH6 q11EdgeS005G015082P06AtanH5 q11EdgeS005G015082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0fa61c9e5e137de6 : q11EdgeS005G015082P06AtanH4 = N3.frac (13263623902956609414663767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanH4_exact : hsum (-q11EdgeS005G015082P06AtanDown ^ 2) 4 2 = q11EdgeS005G015082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61967834671 : Int) * (61967834671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06AtanDown ^ 2) = (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) := pow_two q11EdgeS005G015082P06AtanDown
  have hBridge8 : (q11EdgeS005G015082P06AtanDown ^ 2) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P06AtanDown ^ 2)) = N3.frac (-3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P06AtanH4 = N3.frac (13263623902956609414663767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fa61c9e5e137de6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3840012533812389678241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3840012533812389678241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH5) = N3.frac (-3840012533812389678241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3840012533812389678241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13263623902956609414663767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH5)) = N3.frac (13263623902956609414663767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13263623902956609414663767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13263623902956609414663767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH5)) = q11EdgeS005G015082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P06AtanDown ^ 2) 4 1 q11EdgeS005G015082P06AtanH5 q11EdgeS005G015082P06AtanH4 q11EdgeS005G015082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b281eeff27d3e1a3 : q11EdgeS005G015082P06AtanH3 = N3.frac (144332134721541499992728507928368335205795004797695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanH3_exact : hsum (-q11EdgeS005G015082P06AtanDown ^ 2) 3 3 = q11EdgeS005G015082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61967834671 : Int) * (61967834671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06AtanDown ^ 2) = (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) := pow_two q11EdgeS005G015082P06AtanDown
  have hBridge8 : (q11EdgeS005G015082P06AtanDown ^ 2) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P06AtanDown ^ 2)) = N3.frac (-3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P06AtanH3 = N3.frac (144332134721541499992728507928368335205795004797695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b281eeff27d3e1a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P06AtanH4 = N3.frac (13263623902956609414663767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fa61c9e5e137de6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3840012533812389678241 : Int) * (13263623902956609414663767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-50932482031126987062327215791954820020330993847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH4) = N3.frac (-50932482031126987062327215791954820020330993847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-50932482031126987062327215791954820020330993847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144332134721541499992728507928368335205795004797695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH4)) = N3.frac (144332134721541499992728507928368335205795004797695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144332134721541499992728507928368335205795004797695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144332134721541499992728507928368335205795004797695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH4)) = q11EdgeS005G015082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P06AtanDown ^ 2) 3 2 q11EdgeS005G015082P06AtanH4 q11EdgeS005G015082P06AtanH3 q11EdgeS005G015082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b62e8202e142f090 : q11EdgeS005G015082P06AtanH2 = N3.frac (1221653829859607251593535334801732804019315374924974375148384900034043232293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanH2_exact : hsum (-q11EdgeS005G015082P06AtanDown ^ 2) 2 4 = q11EdgeS005G015082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61967834671 : Int) * (61967834671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06AtanDown ^ 2) = (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) := pow_two q11EdgeS005G015082P06AtanDown
  have hBridge8 : (q11EdgeS005G015082P06AtanDown ^ 2) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P06AtanDown ^ 2)) = N3.frac (-3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P06AtanH2 = N3.frac (1221653829859607251593535334801732804019315374924974375148384900034043232293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b62e8202e142f090
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P06AtanH3 = N3.frac (144332134721541499992728507928368335205795004797695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b281eeff27d3e1a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3840012533812389678241 : Int) * (144332134721541499992728507928368335205795004797695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-554237206362617761537966642621945489826193121965912565977639492348454495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH3) = N3.frac (-554237206362617761537966642621945489826193121965912565977639492348454495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-554237206362617761537966642621945489826193121965912565977639492348454495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221653829859607251593535334801732804019315374924974375148384900034043232293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH3)) = N3.frac (1221653829859607251593535334801732804019315374924974375148384900034043232293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221653829859607251593535334801732804019315374924974375148384900034043232293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221653829859607251593535334801732804019315374924974375148384900034043232293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH3)) = q11EdgeS005G015082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P06AtanDown ^ 2) 2 3 q11EdgeS005G015082P06AtanH3 q11EdgeS005G015082P06AtanH2 q11EdgeS005G015082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ca9de9012bb8bfac : q11EdgeS005G015082P06AtanH1 = N3.frac (2462373860470010344727911679025090984823417075585955947424575011071683138702401405616923416521108667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanH1_exact : hsum (-q11EdgeS005G015082P06AtanDown ^ 2) 1 5 = q11EdgeS005G015082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61967834671 : Int) * (61967834671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06AtanDown ^ 2) = (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) := pow_two q11EdgeS005G015082P06AtanDown
  have hBridge8 : (q11EdgeS005G015082P06AtanDown ^ 2) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P06AtanDown ^ 2)) = N3.frac (-3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P06AtanH1 = N3.frac (2462373860470010344727911679025090984823417075585955947424575011071683138702401405616923416521108667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca9de9012bb8bfac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P06AtanH2 = N3.frac (1221653829859607251593535334801732804019315374924974375148384900034043232293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b62e8202e142f090
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3840012533812389678241 : Int) * (1221653829859607251593535334801732804019315374924974375148384900034043232293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4691166018640800438338391600741707542706647735978001864258045962980644574238429659597793890636613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH2) = N3.frac (-4691166018640800438338391600741707542706647735978001864258045962980644574238429659597793890636613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4691166018640800438338391600741707542706647735978001864258045962980644574238429659597793890636613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462373860470010344727911679025090984823417075585955947424575011071683138702401405616923416521108667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH2)) = N3.frac (2462373860470010344727911679025090984823417075585955947424575011071683138702401405616923416521108667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462373860470010344727911679025090984823417075585955947424575011071683138702401405616923416521108667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462373860470010344727911679025090984823417075585955947424575011071683138702401405616923416521108667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH2)) = q11EdgeS005G015082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P06AtanDown ^ 2) 1 4 q11EdgeS005G015082P06AtanH2 q11EdgeS005G015082P06AtanH1 q11EdgeS005G015082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f24aff5b87e87965 : q11EdgeS005G015082P06AtanH0 = N3.frac (8938040281084001423055148818935079272289628278057396747189100993369963482468472046959318597747172190840617645481001338133093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanH0_exact : hsum (-q11EdgeS005G015082P06AtanDown ^ 2) 0 6 = q11EdgeS005G015082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61967834671 : Int) * (61967834671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P06AtanDown ^ 2) = (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) := pow_two q11EdgeS005G015082P06AtanDown
  have hBridge8 : (q11EdgeS005G015082P06AtanDown ^ 2) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P06AtanDown ^ 2)) = N3.frac (-3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P06AtanH0 = N3.frac (8938040281084001423055148818935079272289628278057396747189100993369963482468472046959318597747172190840617645481001338133093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f24aff5b87e87965
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P06AtanH1 = N3.frac (2462373860470010344727911679025090984823417075585955947424575011071683138702401405616923416521108667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca9de9012bb8bfac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3840012533812389678241 : Int) * (2462373860470010344727911679025090984823417075585955947424575011071683138702401405616923416521108667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9455546487136840102611112055356872262802294095862724769133677043380527819882692432402551368505395084786845404568726414747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH1) = N3.frac (-9455546487136840102611112055356872262802294095862724769133677043380527819882692432402551368505395084786845404568726414747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9455546487136840102611112055356872262802294095862724769133677043380527819882692432402551368505395084786845404568726414747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938040281084001423055148818935079272289628278057396747189100993369963482468472046959318597747172190840617645481001338133093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH1)) = N3.frac (8938040281084001423055148818935079272289628278057396747189100993369963482468472046959318597747172190840617645481001338133093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938040281084001423055148818935079272289628278057396747189100993369963482468472046959318597747172190840617645481001338133093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938040281084001423055148818935079272289628278057396747189100993369963482468472046959318597747172190840617645481001338133093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P06AtanDown ^ 2)) * q11EdgeS005G015082P06AtanH1)) = q11EdgeS005G015082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P06AtanDown ^ 2) 0 5 q11EdgeS005G015082P06AtanH1 q11EdgeS005G015082P06AtanH0 q11EdgeS005G015082P06AtanH1_exact hBridge33
theorem q11EdgeS005G015082P06AtanP0_exact : (q11EdgeS005G015082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G015082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_25a949fedf118e0d : q11EdgeS005G015082P06AtanP1 = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanP1_exact : (q11EdgeS005G015082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G015082P06AtanP1 = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25a949fedf118e0d
  have hBridge2 : q11EdgeS005G015082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61967834671 : Int) * (61967834671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P06AtanDown ^ 2) = (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) := pow_two q11EdgeS005G015082P06AtanDown
  have hBridge10 : (q11EdgeS005G015082P06AtanDown ^ 2) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3840012533812389678241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P06AtanP0 * (q11EdgeS005G015082P06AtanDown ^ 2)) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3840012533812389678241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3840012533812389678241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P06AtanP0 * (q11EdgeS005G015082P06AtanDown ^ 2)) = q11EdgeS005G015082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P06AtanDown ^ 2) 0 q11EdgeS005G015082P06AtanP0 q11EdgeS005G015082P06AtanP1 q11EdgeS005G015082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b7e1dc5a2862c1d3 : q11EdgeS005G015082P06AtanP2 = N3.frac (14745696259836249181910531778218515508854081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanP2_exact : (q11EdgeS005G015082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G015082P06AtanP2 = N3.frac (14745696259836249181910531778218515508854081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b7e1dc5a2862c1d3
  have hBridge2 : q11EdgeS005G015082P06AtanP1 = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25a949fedf118e0d
  have hBridge3 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61967834671 : Int) * (61967834671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P06AtanDown ^ 2) = (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) := pow_two q11EdgeS005G015082P06AtanDown
  have hBridge10 : (q11EdgeS005G015082P06AtanDown ^ 2) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3840012533812389678241 : Int) * (3840012533812389678241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14745696259836249181910531778218515508854081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P06AtanP1 * (q11EdgeS005G015082P06AtanDown ^ 2)) = N3.frac (14745696259836249181910531778218515508854081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14745696259836249181910531778218515508854081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14745696259836249181910531778218515508854081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P06AtanP1 * (q11EdgeS005G015082P06AtanDown ^ 2)) = q11EdgeS005G015082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P06AtanDown ^ 2) 1 q11EdgeS005G015082P06AtanP1 q11EdgeS005G015082P06AtanP2 q11EdgeS005G015082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e2da9c89107884ee : q11EdgeS005G015082P06AtanP3 = N3.frac (56623658457561672826215326517294472355610688894623808250209751521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanP3_exact : (q11EdgeS005G015082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G015082P06AtanP3 = N3.frac (56623658457561672826215326517294472355610688894623808250209751521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2da9c89107884ee
  have hBridge2 : q11EdgeS005G015082P06AtanP2 = N3.frac (14745696259836249181910531778218515508854081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b7e1dc5a2862c1d3
  have hBridge3 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61967834671 : Int) * (61967834671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P06AtanDown ^ 2) = (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) := pow_two q11EdgeS005G015082P06AtanDown
  have hBridge10 : (q11EdgeS005G015082P06AtanDown ^ 2) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14745696259836249181910531778218515508854081 : Int) * (3840012533812389678241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (56623658457561672826215326517294472355610688894623808250209751521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P06AtanP2 * (q11EdgeS005G015082P06AtanDown ^ 2)) = N3.frac (56623658457561672826215326517294472355610688894623808250209751521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56623658457561672826215326517294472355610688894623808250209751521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (56623658457561672826215326517294472355610688894623808250209751521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P06AtanP2 * (q11EdgeS005G015082P06AtanDown ^ 2)) = q11EdgeS005G015082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P06AtanDown ^ 2) 2 q11EdgeS005G015082P06AtanP2 q11EdgeS005G015082P06AtanP3 q11EdgeS005G015082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_178d518978a9417f : q11EdgeS005G015082P06AtanP4 = N3.frac (217435558187348747948279190523800797316334689742941776883158033258581793951905750354561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanP4_exact : (q11EdgeS005G015082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G015082P06AtanP4 = N3.frac (217435558187348747948279190523800797316334689742941776883158033258581793951905750354561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_178d518978a9417f
  have hBridge2 : q11EdgeS005G015082P06AtanP3 = N3.frac (56623658457561672826215326517294472355610688894623808250209751521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2da9c89107884ee
  have hBridge3 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61967834671 : Int) * (61967834671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P06AtanDown ^ 2) = (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) := pow_two q11EdgeS005G015082P06AtanDown
  have hBridge10 : (q11EdgeS005G015082P06AtanDown ^ 2) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56623658457561672826215326517294472355610688894623808250209751521 : Int) * (3840012533812389678241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (217435558187348747948279190523800797316334689742941776883158033258581793951905750354561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P06AtanP3 * (q11EdgeS005G015082P06AtanDown ^ 2)) = N3.frac (217435558187348747948279190523800797316334689742941776883158033258581793951905750354561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217435558187348747948279190523800797316334689742941776883158033258581793951905750354561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (217435558187348747948279190523800797316334689742941776883158033258581793951905750354561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P06AtanP3 * (q11EdgeS005G015082P06AtanDown ^ 2)) = q11EdgeS005G015082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P06AtanDown ^ 2) 3 q11EdgeS005G015082P06AtanP3 q11EdgeS005G015082P06AtanP4 q11EdgeS005G015082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1bff902fbd5520b0 : q11EdgeS005G015082P06AtanP5 = N3.frac (834955268735912357317222609937046636989384440219759366414351557455490485071835320936852706072312482456807201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanP5_exact : (q11EdgeS005G015082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G015082P06AtanP5 = N3.frac (834955268735912357317222609937046636989384440219759366414351557455490485071835320936852706072312482456807201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bff902fbd5520b0
  have hBridge2 : q11EdgeS005G015082P06AtanP4 = N3.frac (217435558187348747948279190523800797316334689742941776883158033258581793951905750354561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_178d518978a9417f
  have hBridge3 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61967834671 : Int) * (61967834671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P06AtanDown ^ 2) = (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) := pow_two q11EdgeS005G015082P06AtanDown
  have hBridge10 : (q11EdgeS005G015082P06AtanDown ^ 2) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217435558187348747948279190523800797316334689742941776883158033258581793951905750354561 : Int) * (3840012533812389678241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (834955268735912357317222609937046636989384440219759366414351557455490485071835320936852706072312482456807201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P06AtanP4 * (q11EdgeS005G015082P06AtanDown ^ 2)) = N3.frac (834955268735912357317222609937046636989384440219759366414351557455490485071835320936852706072312482456807201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (834955268735912357317222609937046636989384440219759366414351557455490485071835320936852706072312482456807201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (834955268735912357317222609937046636989384440219759366414351557455490485071835320936852706072312482456807201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P06AtanP4 * (q11EdgeS005G015082P06AtanDown ^ 2)) = q11EdgeS005G015082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P06AtanDown ^ 2) 4 q11EdgeS005G015082P06AtanP4 q11EdgeS005G015082P06AtanP5 q11EdgeS005G015082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fbc9ba1534d9c242 : q11EdgeS005G015082P06AtanP6 = N3.frac (3206238697118595561401704605671743725099265205088682395598031462708954135984020177555937003039873877491778367506543692200561813441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanP6_exact : (q11EdgeS005G015082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G015082P06AtanP6 = N3.frac (3206238697118595561401704605671743725099265205088682395598031462708954135984020177555937003039873877491778367506543692200561813441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fbc9ba1534d9c242
  have hBridge2 : q11EdgeS005G015082P06AtanP5 = N3.frac (834955268735912357317222609937046636989384440219759366414351557455490485071835320936852706072312482456807201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bff902fbd5520b0
  have hBridge3 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61967834671 : Int) * (61967834671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3840012533812389678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P06AtanDown ^ 2) = (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanDown) := pow_two q11EdgeS005G015082P06AtanDown
  have hBridge10 : (q11EdgeS005G015082P06AtanDown ^ 2) = N3.frac (3840012533812389678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (834955268735912357317222609937046636989384440219759366414351557455490485071835320936852706072312482456807201 : Int) * (3840012533812389678241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3206238697118595561401704605671743725099265205088682395598031462708954135984020177555937003039873877491778367506543692200561813441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P06AtanP5 * (q11EdgeS005G015082P06AtanDown ^ 2)) = N3.frac (3206238697118595561401704605671743725099265205088682395598031462708954135984020177555937003039873877491778367506543692200561813441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3206238697118595561401704605671743725099265205088682395598031462708954135984020177555937003039873877491778367506543692200561813441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3206238697118595561401704605671743725099265205088682395598031462708954135984020177555937003039873877491778367506543692200561813441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P06AtanP5 * (q11EdgeS005G015082P06AtanDown ^ 2)) = q11EdgeS005G015082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P06AtanDown ^ 2) 5 q11EdgeS005G015082P06AtanP5 q11EdgeS005G015082P06AtanP6 q11EdgeS005G015082P06AtanP5_exact hBridge19
def q11EdgeS005G015082P06AtanSeries : QI := ⟨((8704656422312829212880137352571253477913532852196296825159336365313353245381765083151083068109647566411338096753831194186668925879935060912227998996123422615449 : Rat) / (45045 * 2 ^ 520)), ((8704656422453449753206950849370324157710517979830580317399949287956167555302020702765287222025307581574410670536998605737486860387322255408425076198632201066599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G015082P06AtanShifted : QI := ⟨((4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G015082P06AtanPositive : QI := ⟨((4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G015082P06AtanValue : QI := ⟨((-331259236887 : Rat) / 1099511627776), ((-331259236885 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f27f55d3b722d78d : q11EdgeS005G015082P06AtanSeries.lo = N3.frac (8704656422312829212880137352571253477913532852196296825159336365313353245381765083151083068109647566411338096753831194186668925879935060912227998996123422615449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_598ec0d42b5cdce4 : q11EdgeS005G015082P06AtanSeries.hi = N3.frac (8704656422453449753206950849370324157710517979830580317399949287956167555302020702765287222025307581574410670536998605737486860387322255408425076198632201066599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanSeries_exact : atser q11EdgeS005G015082P06AtanRatio = q11EdgeS005G015082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082P06AtanRatio q11EdgeS005G015082P06AtanDown q11EdgeS005G015082P06AtanUp q11EdgeS005G015082P06AtanH0 q11EdgeS005G015082P06AtanP6 q11EdgeS005G015082P06AtanSeries
    q11EdgeS005G015082P06AtanDown_exact q11EdgeS005G015082P06AtanUp_exact q11EdgeS005G015082P06AtanH0_exact q11EdgeS005G015082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P06AtanDown = N3.frac (61967834671) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P06AtanUp = N3.frac (3872989667) (68719476736) := by simp only [q11EdgeS005G015082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P06AtanH0 = N3.frac (8938040281084001423055148818935079272289628278057396747189100993369963482468472046959318597747172190840617645481001338133093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f24aff5b87e87965
  have hBridge7 : q11EdgeS005G015082P06AtanP6 = N3.frac (3206238697118595561401704605671743725099265205088682395598031462708954135984020177555937003039873877491778367506543692200561813441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fbc9ba1534d9c242
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (61967834671 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G015082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (61967834671 : Int) * (8938040281084001423055148818935079272289628278057396747189100993369963482468472046959318597747172190840617645481001338133093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (553871002420951768847010189727069906627522676762707178678467394330271764218913682775960003128012319379780254766691981192961274817867403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanH0) = N3.frac (553871002420951768847010189727069906627522676762707178678467394330271764218913682775960003128012319379780254766691981192961274817867403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61967834671 : Int) * (3206238697118595561401704605671743725099265205088682395598031462708954135984020177555937003039873877491778367506543692200561813441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (198683669498807573828655260021845864053232939292518378583647031854204771689979414260714369058866128861102230039419778028922326628627833612911 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanP6) = N3.frac (198683669498807573828655260021845864053232939292518378583647031854204771689979414260714369058866128861102230039419778028922326628627833612911) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (198683669498807573828655260021845864053232939292518378583647031854204771689979414260714369058866128861102230039419778028922326628627833612911 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (198683669498807573828655260021845864053232939292518378583647031854204771689979414260714369058866128861102230039419778028922326628627833612911 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanP6) / (13 : Rat)) = N3.frac (198683669498807573828655260021845864053232939292518378583647031854204771689979414260714369058866128861102230039419778028922326628627833612911) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((553871002420951768847010189727069906627522676762707178678467394330271764218913682775960003128012319379780254766691981192961274817867403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (198683669498807573828655260021845864053232939292518378583647031854204771689979414260714369058866128861102230039419778028922326628627833612911 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8704656422312829212880137352571253477913532852196296825159336365313353245381765083151083068109647566411338096753831194186668925879935060912227998996123422615449 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanH0) - ((q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanP6) / (13 : Rat))) = N3.frac (8704656422312829212880137352571253477913532852196296825159336365313353245381765083151083068109647566411338096753831194186668925879935060912227998996123422615449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((553871002420951768847010189727069906627522676762707178678467394330271764218913682775960003128012319379780254766691981192961274817867403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (198683669498807573828655260021845864053232939292518378583647031854204771689979414260714369058866128861102230039419778028922326628627833612911 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8704656422312830589757966979307740110494484803588134714063605662465716830055695832790150879666988393161915674696104201625123099058996801343951535387010360088679 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanH0) + ((q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanP6) / (13 : Rat))) = N3.frac (8704656422312830589757966979307740110494484803588134714063605662465716830055695832790150879666988393161915674696104201625123099058996801343951535387010360088679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((3872989667 : Int) * 1099511627776 - (61967834671 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G015082P06AtanUp - q11EdgeS005G015082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8704656422312830589757966979307740110494484803588134714063605662465716830055695832790150879666988393161915674696104201625123099058996801343951535387010360088679 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8704656422453449753206950849370324157710517979830580317399949287956167555302020702765287222025307581574410670536998605737486860387322255408425076198632201066599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanH0) + ((q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P06AtanUp - q11EdgeS005G015082P06AtanDown)) = N3.frac (8704656422453449753206950849370324157710517979830580317399949287956167555302020702765287222025307581574410670536998605737486860387322255408425076198632201066599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G015082P06AtanSeries.lo = N3.frac (8704656422312829212880137352571253477913532852196296825159336365313353245381765083151083068109647566411338096753831194186668925879935060912227998996123422615449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f27f55d3b722d78d
  have hBridge52 : q11EdgeS005G015082P06AtanSeries.hi = N3.frac (8704656422453449753206950849370324157710517979830580317399949287956167555302020702765287222025307581574410670536998605737486860387322255408425076198632201066599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_598ec0d42b5cdce4
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8704656422312829212880137352571253477913532852196296825159336365313353245381765083151083068109647566411338096753831194186668925879935060912227998996123422615449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8704656422312829212880137352571253477913532852196296825159336365313353245381765083151083068109647566411338096753831194186668925879935060912227998996123422615449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanH0) - ((q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanP6) / (13 : Rat))) = q11EdgeS005G015082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8704656422453449753206950849370324157710517979830580317399949287956167555302020702765287222025307581574410670536998605737486860387322255408425076198632201066599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8704656422453449753206950849370324157710517979830580317399949287956167555302020702765287222025307581574410670536998605737486860387322255408425076198632201066599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanH0) + ((q11EdgeS005G015082P06AtanDown * q11EdgeS005G015082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P06AtanUp - q11EdgeS005G015082P06AtanDown)) = q11EdgeS005G015082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d0ffa17806f04727 : q11EdgeS005G015082P06AtanShifted.lo = N3.frac (4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34eac87e47c06f7e : q11EdgeS005G015082P06AtanShifted.hi = N3.frac (4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanShifted_exact : atanS q11EdgeS005G015082P06AtanReduced = q11EdgeS005G015082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082P06AtanReduced q11EdgeS005G015082P06AtanRatio q11EdgeS005G015082P06AtanIndex q11EdgeS005G015082P06AtanSeries q11EdgeS005G015082P06AtanShifted
    q11EdgeS005G015082P06AtanIndex_exact q11EdgeS005G015082P06AtanRatio_exact q11EdgeS005G015082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P06AtanSeries.lo = N3.frac (8704656422312829212880137352571253477913532852196296825159336365313353245381765083151083068109647566411338096753831194186668925879935060912227998996123422615449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f27f55d3b722d78d
  have hBridge9 : q11EdgeS005G015082P06AtanSeries.hi = N3.frac (8704656422453449753206950849370324157710517979830580317399949287956167555302020702765287222025307581574410670536998605737486860387322255408425076198632201066599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_598ec0d42b5cdce4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8704656422312829212880137352571253477913532852196296825159336365313353245381765083151083068109647566411338096753831194186668925879935060912227998996123422615449 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G015082P06AtanSeries.lo) = N3.frac (4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8704656422453449753206950849370324157710517979830580317399949287956167555302020702765287222025307581574410670536998605737486860387322255408425076198632201066599 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G015082P06AtanSeries.hi) = N3.frac (4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082P06AtanShifted.lo = N3.frac (4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0ffa17806f04727
  have hBridge21 : q11EdgeS005G015082P06AtanShifted.hi = N3.frac (4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34eac87e47c06f7e
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G015082P06AtanSeries.lo) = q11EdgeS005G015082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G015082P06AtanSeries.hi) = q11EdgeS005G015082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_39a8b89ce91f1365 : q11EdgeS005G015082P06AtanPositive.lo = N3.frac (4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af57dc851584efd9 : q11EdgeS005G015082P06AtanPositive.hi = N3.frac (4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P06AtanPositive_exact : atanP q11EdgeS005G015082P06AtanMagnitude = q11EdgeS005G015082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082P06AtanMagnitude q11EdgeS005G015082P06AtanReduced q11EdgeS005G015082P06AtanShifted q11EdgeS005G015082P06AtanPositive
    q11EdgeS005G015082P06AtanReduced_exact q11EdgeS005G015082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P06AtanMagnitude = N3.frac (129648199926567471) (417227179750000000) := by simp only [q11EdgeS005G015082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (129648199926567471 : Int) * 1 ≤ (1 : Int) * 417227179750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P06AtanShifted.lo = N3.frac (4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0ffa17806f04727
  have hBridge10 : q11EdgeS005G015082P06AtanShifted.hi = N3.frac (4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34eac87e47c06f7e
  have hBridge11 : q11EdgeS005G015082P06AtanPositive.lo = N3.frac (4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39a8b89ce91f1365
  have hBridge12 : q11EdgeS005G015082P06AtanPositive.hi = N3.frac (4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af57dc851584efd9
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G015082P06AtanShifted.lo = q11EdgeS005G015082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G015082P06AtanShifted.hi = q11EdgeS005G015082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G015082P06AtanValue_exact : atanI q11EdgeS005G015082P06AtanArgument = q11EdgeS005G015082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082P06AtanArgument q11EdgeS005G015082P06AtanMagnitude q11EdgeS005G015082P06AtanPositive q11EdgeS005G015082P06AtanValue
    q11EdgeS005G015082P06AtanMagnitude_exact q11EdgeS005G015082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P06AtanArgument = N3.frac (-129648199926567471) (417227179750000000) := by simp only [q11EdgeS005G015082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-129648199926567471 : Int) * 1 < (0 : Int) * 417227179750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P06AtanPositive.lo = N3.frac (4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39a8b89ce91f1365
  have hBridge10 : q11EdgeS005G015082P06AtanPositive.hi = N3.frac (4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af57dc851584efd9
  have hBridge11 : (-q11EdgeS005G015082P06AtanPositive.hi) = N3.frac (-4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-331259236887 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5340844184598782014045124144382293440966148013003320806717231895741759812497223239955204207114414749525374273416202117058885180390179751777281432692862347272393453416210235392 rfl
  have hInt14 : (-4442348172735956715892387487494127119045253911358899186116709362383814744485857545643095168495307874309539750911605133352823505651138826656230786251409285044366468315936441783 : Int) * 1099511627776 < ((-331259236887 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9404143808669389039429288844977626940193716083397664537510254071847274873407633292516485923767620526360794795236392222802133951720761001231436919833481844727606546583789764607 rfl
  have hBridge15 : (rdn (-q11EdgeS005G015082P06AtanPositive.hi)) = N3.frac (-331259236887) 1099511627776 := root129_rdn_cert (-331259236887 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G015082P06AtanPositive.lo) = N3.frac (-4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-331259236885 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5340988593128061382560669839094833911825337085817310130826485270130686348778776008525773061159168219253022563845564413717581329215660256353506084204446565883924862352937189375 rfl
  have hInt19 : (-4442348172722546096096012374254871786631738357967547023782981083676523188882217063109333481539683538826853396007739068138688312126395131421314171990549221999657510919965784649 : Int) * 1099511627776 ≤ (-331259236885 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9403999400140109670913743150265086469334527010583675213401000697458348337126080523945917069722867056633146504807029926143437802895280496655212268321897626116075137647062810624 rfl
  have hBridge20 : (rup (-q11EdgeS005G015082P06AtanPositive.lo)) = N3.frac (-331259236885) 1099511627776 := root129_rup_cert (-331259236885 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G015082P06AtanValue.lo = N3.frac (-331259236887) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G015082P06AtanValue.hi = N3.frac (-331259236885) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-331259236887 : Int) * 1099511627776 = (-331259236887 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G015082P06AtanPositive.hi)) = q11EdgeS005G015082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-331259236885 : Int) * 1099511627776 = (-331259236885 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G015082P06AtanPositive.lo)) = q11EdgeS005G015082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G015082P06 : EV := ⟨⟨((-14908618695 : Rat) / 549755813888), ((-29817237387 : Rat) / 1099511627776)⟩, ⟨((30823402511 : Rat) / 274877906944), ((61646805023 : Rat) / 549755813888)⟩, ⟨((-331259236887 : Rat) / 1099511627776), ((-331259236885 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G015082P06AtU_exact : edge q11EdgeS005G015082P06U q11EdgeS005G015082Y = q11EdgeS005G015082P06 := by
  refine q11Edge082_exact q11EdgeS005G015082P06U q11EdgeS005G015082Y q11EdgeS005G015082P06LogArgument q11EdgeS005G015082P06AtanArgument q11EdgeS005G015082P06LogValue q11EdgeS005G015082P06AtanValue q11EdgeS005G015082P06
    q11EdgeS005G015082P06LogArgument_exact q11EdgeS005G015082P06AtanArgument_exact q11EdgeS005G015082P06LogValue_exact q11EdgeS005G015082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P06U = N3.frac (-129648199926567471) (390560945858605000) := by simp only [q11EdgeS005G015082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (390560945858605000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-129648199926567471 : Int) * 1 < (0 : Int) * 390560945858605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G015082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082P06LogValue.lo = N3.frac (30823402511) (137438953472) := by simp only [q11EdgeS005G015082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082P06LogValue.hi = N3.frac (61646805023) (274877906944) := by simp only [q11EdgeS005G015082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (30823402511 : Int) * (274877906944 : Int) = (30823402511 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.lo) = N3.frac (30823402511) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (61646805023 : Int) * (549755813888 : Int) = (61646805023 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.hi) = N3.frac (61646805023) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082P06AtanValue.lo = N3.frac (-331259236887) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082P06AtanValue.hi = N3.frac (-331259236885) (1099511627776) := by simp only [q11EdgeS005G015082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((61646805023 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-488109008865 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.hi) - (1 : Rat)) = N3.frac (-488109008865) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (42942630132672898948661248000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-129648199926567471 : Int) * (-488109008865 : Int) * (42942630132672898948661248000 : Int) = (12656490873457642810271926083 : Int) * 390560945858605000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.hi) - (1 : Rat))) = N3.frac (12656490873457642810271926083) (42942630132672898948661248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (-331259236887 : Int) * (5367828766584112368582656 : Int) = (-1727629464656252242978125 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082P06AtanValue.lo) = N3.frac (-1727629464656252242978125) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42942630132672898948661248000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (42942630132672898948661248000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((12656490873457642810271926083 : Int) * 5367828766584112368582656 + (-1727629464656252242978125 : Int) * 42942630132672898948661248000) * (42942630132672898948661248000 : Int) = (-1164544843792375133553073917 : Int) * 42942630132672898948661248000 * 5367828766584112368582656 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P06AtanValue.lo)) = N3.frac (-1164544843792375133553073917) (42942630132672898948661248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((30823402511 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-244054504433 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.lo) - (1 : Rat)) = N3.frac (-244054504433) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (107356575331682247371653120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-129648199926567471 : Int) * (-244054504433 : Int) * (107356575331682247371653120000 : Int) = (31641227183708931125643098943 : Int) * 390560945858605000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.lo) - (1 : Rat))) = N3.frac (31641227183708931125643098943) (107356575331682247371653120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (-331259236885 : Int) * (5367828766584112368582656 : Int) = (-1727629464645821563484375 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082P06AtanValue.hi) = N3.frac (-1727629464645821563484375) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (107356575331682247371653120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (107356575331682247371653120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((31641227183708931125643098943 : Int) * 5367828766584112368582656 + (-1727629464645821563484375 : Int) * 107356575331682247371653120000) * (107356575331682247371653120000 : Int) = (-2911362109207500144044401057 : Int) * 107356575331682247371653120000 * 5367828766584112368582656 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P06AtanValue.hi)) = N3.frac (-2911362109207500144044401057) (107356575331682247371653120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42942630132672898948661248000 : Nat) := by decide +kernel
  have hInt79 : (-29817237390 : Int) * 42942630132672898948661248000 ≤ (-1164544843792375133553073917 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1164544843792375133553073917 : Int) * 1099511627776 < ((-29817237390 : Int)+1) * 42942630132672898948661248000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P06AtanValue.lo))) = N3.frac (-29817237390) 1099511627776 := root129_rdn_cert (-29817237390 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (107356575331682247371653120000 : Nat) := by decide +kernel
  have hInt83 : ((-29817237387 : Int)-1) * 107356575331682247371653120000 < (-2911362109207500144044401057 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2911362109207500144044401057 : Int) * 1099511627776 ≤ (-29817237387 : Int) * 107356575331682247371653120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P06AtanValue.hi))) = N3.frac (-29817237387) 1099511627776 := root129_rup_cert (-29817237387 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082P06.g.lo = N3.frac (-14908618695) (549755813888) := by simp only [q11EdgeS005G015082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-29817237390 : Int) * 549755813888 = (-14908618695 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P06AtanValue.lo))) = q11EdgeS005G015082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082P06.g.hi = N3.frac (-29817237387) (1099511627776) := by simp only [q11EdgeS005G015082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-29817237387 : Int) * 1099511627776 = (-29817237387 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P06AtanValue.hi))) = q11EdgeS005G015082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082P06.l.lo = N3.frac (30823402511) (274877906944) := by simp only [q11EdgeS005G015082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (30823402511 : Int) * 274877906944 = (30823402511 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.lo) = q11EdgeS005G015082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082P06.l.hi = N3.frac (61646805023) (549755813888) := by simp only [q11EdgeS005G015082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (61646805023 : Int) * 549755813888 = (61646805023 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P06LogValue.hi) = q11EdgeS005G015082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082P06.a.lo = N3.frac (-331259236887) (1099511627776) := by simp only [q11EdgeS005G015082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-331259236887 : Int) * 1099511627776 = (-331259236887 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082P06AtanValue.lo = q11EdgeS005G015082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082P06.a.hi = N3.frac (-331259236885) (1099511627776) := by simp only [q11EdgeS005G015082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-331259236885 : Int) * 1099511627776 = (-331259236885 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082P06AtanValue.hi = q11EdgeS005G015082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082P06_exact : edge (q11EdgeS005G015082X - pinnedEdge 6) q11EdgeS005G015082Y = q11EdgeS005G015082P06 := by
  rw [q11EdgeS005G015082P06U_exact]
  exact q11EdgeS005G015082P06AtU_exact

end Li2Lean.P0.Q11Data
end
