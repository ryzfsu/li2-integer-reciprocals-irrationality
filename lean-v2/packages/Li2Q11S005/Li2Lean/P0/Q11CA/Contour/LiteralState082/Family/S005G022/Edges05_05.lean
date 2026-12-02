/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G022.Coordinates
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

def q11EdgeS005G022082P05U : Rat := ((-524262259868427839947 : Rat) / 901025175447159422500)
def q11EdgeS005G022082P05LogArgument : Rat := ((885112713616483577729290296241012248962809 : Rat) / 811846366789584419021874424130533506250000)
def q11EdgeS005G022082P05AtanArgument : Rat := ((-524262259868427839947 : Rat) / 781192547643750000000)
theorem q11EdgeS005G022082P05U_exact : q11EdgeS005G022082X - pinnedEdge 5 = q11EdgeS005G022082P05U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 32 - (28 : Int) * 1802050350894318845000) * (901025175447159422500 : Int) = (-524262259868427839947 : Int) * 1802050350894318845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X - pinnedEdge 5) = N3.frac (-524262259868427839947) (901025175447159422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082P05U = N3.frac (-524262259868427839947) (901025175447159422500) := by simp only [q11EdgeS005G022082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-524262259868427839947 : Int) * 901025175447159422500 = (-524262259868427839947 : Int) * 901025175447159422500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X - pinnedEdge 5) = q11EdgeS005G022082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082P05LogArgument_exact : q11EdgeS005G022082P05U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082P05LogArgument := by
  have hBridge1 : q11EdgeS005G022082P05U = N3.frac (-524262259868427839947) (901025175447159422500) := by simp only [q11EdgeS005G022082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-524262259868427839947 : Int) * (-524262259868427839947 : Int) * (811846366789584419021874424130533506250000 : Int) = (274850917122350964052376233741012248962809 : Int) * 901025175447159422500 * 901025175447159422500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P05U * q11EdgeS005G022082P05U) = N3.frac (274850917122350964052376233741012248962809) (811846366789584419021874424130533506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05U ^ 2) = (q11EdgeS005G022082P05U * q11EdgeS005G022082P05U) := pow_two q11EdgeS005G022082P05U
  have hBridge8 : (q11EdgeS005G022082P05U ^ 2) = N3.frac (274850917122350964052376233741012248962809) (811846366789584419021874424130533506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (312477019057500000 : Int) * (312477019057500000 : Int) * (129895418686333507043499907860885361 : Int) = (97641887439061218188306250000000000 : Int) * 360410070178863769 * 360410070178863769 := by decide +kernel
  have hBridge14 : (q11EdgeS005G022082Y * q11EdgeS005G022082Y) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G022082Y ^ 2) = (q11EdgeS005G022082Y * q11EdgeS005G022082Y) := pow_two q11EdgeS005G022082Y
  have hBridge16 : (q11EdgeS005G022082Y ^ 2) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := hBridge15.trans hBridge14
  have hInt17 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((274850917122350964052376233741012248962809 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 811846366789584419021874424130533506250000) * (811846366789584419021874424130533506250000 : Int) = (885112713616483577729290296241012248962809 : Int) * 811846366789584419021874424130533506250000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082P05U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (885112713616483577729290296241012248962809) (811846366789584419021874424130533506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082P05LogArgument = N3.frac (885112713616483577729290296241012248962809) (811846366789584419021874424130533506250000) := by simp only [q11EdgeS005G022082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (885112713616483577729290296241012248962809 : Int) * 811846366789584419021874424130533506250000 = (885112713616483577729290296241012248962809 : Int) * 811846366789584419021874424130533506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082P05U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082P05AtanArgument_exact : q11EdgeS005G022082P05U / q11EdgeS005G022082Y = q11EdgeS005G022082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G022082P05U = N3.frac (-524262259868427839947) (901025175447159422500) := by simp only [q11EdgeS005G022082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-524262259868427839947 : Int) * 360410070178863769 * (781192547643750000000 : Int) = (-524262259868427839947 : Int) * 901025175447159422500 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P05U / q11EdgeS005G022082Y) = N3.frac (-524262259868427839947) (781192547643750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082P05AtanArgument = N3.frac (-524262259868427839947) (781192547643750000000) := by simp only [q11EdgeS005G022082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-524262259868427839947 : Int) * 781192547643750000000 = (-524262259868427839947 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P05U / q11EdgeS005G022082Y) = q11EdgeS005G022082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082P05LogK : Int := 0
def q11EdgeS005G022082P05LogDown : Rat := ((1198738776601 : Rat) / 1099511627776)
def q11EdgeS005G022082P05LogUp : Rat := ((599369388301 : Rat) / 549755813888)
def q11EdgeS005G022082P05LogY : Rat := ((99227148825 : Rat) / 2298250404377)
theorem q11EdgeS005G022082P05LogK_exact : logRed q11EdgeS005G022082P05LogArgument = q11EdgeS005G022082P05LogK := by
  have hBridge1 : q11EdgeS005G022082P05LogArgument = N3.frac (885112713616483577729290296241012248962809) (811846366789584419021874424130533506250000) := by simp only [q11EdgeS005G022082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (811846366789584419021874424130533506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-97616073949755716255766887224356471909911 : Int) * 885112713616483577729290296241012248962809 + (106425589422695804764435686676376484357126 : Int) * 811846366789584419021874424130533506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082P05LogArgument.num = (885112713616483577729290296241012248962809 : Int) ∧ q11EdgeS005G022082P05LogArgument.den = (811846366789584419021874424130533506250000 : Nat) := N3.canonical hInt2 (-97616073949755716255766887224356471909911) (106425589422695804764435686676376484357126) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 885112713616483577729290296241012248962809 := by decide +kernel
  have hInt6 : (885112713616483577729290296241012248962809 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 885112713616483577729290296241012248962809 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 139 ≤ 811846366789584419021874424130533506250000 := by decide +kernel
  have hInt9 : (811846366789584419021874424130533506250000 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 811846366789584419021874424130533506250000 = 139 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (885112713616483577729290296241012248962809 : Int) * 1 * (811846366789584419021874424130533506250000 : Int) = (885112713616483577729290296241012248962809 : Int) * 811846366789584419021874424130533506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P05LogArgument / pow2z (0 : Int)) = N3.frac (885112713616483577729290296241012248962809) (811846366789584419021874424130533506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (811846366789584419021874424130533506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (885112713616483577729290296241012248962809 : Int) * 3 ≤ (4 : Int) * 811846366789584419021874424130533506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G022082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (811846366789584419021874424130533506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 811846366789584419021874424130533506250000 ≤ (885112713616483577729290296241012248962809 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G022082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 139 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 885112713616483577729290296241012248962809 : Int) - (Nat.log2 811846366789584419021874424130533506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G022082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G022082P05LogDown_exact : rdn (q11EdgeS005G022082P05LogArgument / pow2z q11EdgeS005G022082P05LogK) = q11EdgeS005G022082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P05LogArgument = N3.frac (885112713616483577729290296241012248962809) (811846366789584419021874424130533506250000) := by simp only [q11EdgeS005G022082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (885112713616483577729290296241012248962809 : Int) * 1 * (811846366789584419021874424130533506250000 : Int) = (885112713616483577729290296241012248962809 : Int) * 811846366789584419021874424130533506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P05LogArgument / pow2z q11EdgeS005G022082P05LogK) = N3.frac (885112713616483577729290296241012248962809) (811846366789584419021874424130533506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (811846366789584419021874424130533506250000 : Nat) := by decide +kernel
  have hInt17 : (1198738776601 : Int) * 811846366789584419021874424130533506250000 ≤ (885112713616483577729290296241012248962809 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (885112713616483577729290296241012248962809 : Int) * 1099511627776 < ((1198738776601 : Int)+1) * 811846366789584419021874424130533506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082P05LogArgument / pow2z q11EdgeS005G022082P05LogK)) = N3.frac (1198738776601) 1099511627776 := root129_rdn_cert (1198738776601 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P05LogDown = N3.frac (1198738776601) (1099511627776) := by simp only [q11EdgeS005G022082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1198738776601 : Int) * 1099511627776 = (1198738776601 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082P05LogArgument / pow2z q11EdgeS005G022082P05LogK)) = q11EdgeS005G022082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P05LogUp_exact : rup (q11EdgeS005G022082P05LogArgument / pow2z q11EdgeS005G022082P05LogK) = q11EdgeS005G022082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P05LogArgument = N3.frac (885112713616483577729290296241012248962809) (811846366789584419021874424130533506250000) := by simp only [q11EdgeS005G022082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (811846366789584419021874424130533506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (885112713616483577729290296241012248962809 : Int) * 1 * (811846366789584419021874424130533506250000 : Int) = (885112713616483577729290296241012248962809 : Int) * 811846366789584419021874424130533506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P05LogArgument / pow2z q11EdgeS005G022082P05LogK) = N3.frac (885112713616483577729290296241012248962809) (811846366789584419021874424130533506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (811846366789584419021874424130533506250000 : Nat) := by decide +kernel
  have hInt17 : ((1198738776602 : Int)-1) * 811846366789584419021874424130533506250000 < (885112713616483577729290296241012248962809 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (885112713616483577729290296241012248962809 : Int) * 1099511627776 ≤ (1198738776602 : Int) * 811846366789584419021874424130533506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082P05LogArgument / pow2z q11EdgeS005G022082P05LogK)) = N3.frac (1198738776602) 1099511627776 := root129_rup_cert (1198738776602 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P05LogUp = N3.frac (599369388301) (549755813888) := by simp only [q11EdgeS005G022082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1198738776602 : Int) * 549755813888 = (599369388301 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082P05LogArgument / pow2z q11EdgeS005G022082P05LogK)) = q11EdgeS005G022082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P05LogY_exact : logCoordinate q11EdgeS005G022082P05LogDown = q11EdgeS005G022082P05LogY := by
  have hBridge1 : q11EdgeS005G022082P05LogDown = N3.frac (1198738776601) (1099511627776) := by simp only [q11EdgeS005G022082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1198738776601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (99227148825 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082P05LogDown - (1 : Rat)) = N3.frac (99227148825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1198738776601 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2298250404377 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P05LogDown + (1 : Rat)) = N3.frac (2298250404377) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (99227148825 : Int) * 1099511627776 * (2298250404377 : Int) = (99227148825 : Int) * 1099511627776 * (2298250404377 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082P05LogDown - (1 : Rat)) / (q11EdgeS005G022082P05LogDown + (1 : Rat))) = N3.frac (99227148825) (2298250404377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082P05LogDown = ((q11EdgeS005G022082P05LogDown - (1 : Rat)) / (q11EdgeS005G022082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082P05LogDown = N3.frac (99227148825) (2298250404377) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (99227148825 : Int) * 2298250404377 = (99227148825 : Int) * 2298250404377 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082P05LogDown = q11EdgeS005G022082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082P05LogH0 : Rat := ((45251836546445877418548660328417357379418634583319646182829919455814095616167665860873961161516151352250120890030795580253764 : Rat) / 45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139)
def q11EdgeS005G022082P05LogH1 : Rat := ((8571514420288034621328846191230670563364495665549090529425570727892781461083790829109828322201355691 : Rat) / 25685776630040690127688125550521389835291753937926673798341696863817560295053739994062929130965039073)
def q11EdgeS005G022082P05LogH2 : Rat := ((1623138090600589376391916835588531699313646433441337201550237751798548140704 : Rat) / 8104883202383384623687476330701014077242840270453196404099369409611447937895)
def q11EdgeS005G022082P05LogH3 : Rat := ((307335146839108089690572329975172551721681011454551 : Rat) / 2148226679813835969637984427627933934915397807709357)
def q11EdgeS005G022082P05LogH4 : Rat := ((58190118376984932518265044 : Rat) / 522913537200685358055054771)
def q11EdgeS005G022082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P05LogP1 : Rat := ((9846027063938698880625 : Rat) / 5281954921219044020758129)
def q11EdgeS005G022082P05LogP2 : Rat := ((96944248943813315135164268297236628000390625 : Rat) / 27899047789790077527766031527635505648251919580641)
def q11EdgeS005G022082P05LogP3 : Rat := ((954515698793996525207163786041533836632822865806200586750244140625 : Rat) / 147361512770606993157954115103654801404415277644603570983624898356571780689)
def q11EdgeS005G022082P05LogP4 : Rat := ((9398187403280049067114610519520588039705219543018360733615568109417600115625152587890625 : Rat) / 778356867576990609929943198500648176827022846603838599949748389812653342274355757395846337301970881)
def q11EdgeS005G022082P05LogP5 : Rat := ((92534807524663126078141316010599760017868535867428325129076626697912823500340930293086781140332126617431640625 : Rat) / 4111245887162925316349021538931561449967989346792533261095966018319856828527524156860160600007216926920310644549587502041649)
def q11EdgeS005G022082P05LogP6 : Rat := ((911100219244191499565811553708564931616953353090552294050814066864480773920280946835932194487259834115988709442749083042144775390625 : Rat) / 21715415446041767932894684360536356890984839697933059632843407950701990378594008111321835499578935599848661704034917959749086406935424227724313314721)
theorem q11EdgeS005G022082P05LogH6_exact : hsum (q11EdgeS005G022082P05LogY ^ 2) 6 0 = q11EdgeS005G022082P05LogH6 := by
  have hBridge1 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge8 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082P05LogH5_exact : hsum (q11EdgeS005G022082P05LogY ^ 2) 5 1 = q11EdgeS005G022082P05LogH5 := by
  have hBridge1 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge8 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9846027063938698880625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5281954921219044020758129 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH6)) = q11EdgeS005G022082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P05LogY ^ 2) 5 0 q11EdgeS005G022082P05LogH6 q11EdgeS005G022082P05LogH5 q11EdgeS005G022082P05LogH6_exact hBridge32
theorem q11EdgeS005G022082P05LogH4_exact : hsum (q11EdgeS005G022082P05LogY ^ 2) 4 2 = q11EdgeS005G022082P05LogH4 := by
  have hBridge1 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge8 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P05LogH4 = N3.frac (58190118376984932518265044) (522913537200685358055054771) := by simp only [q11EdgeS005G022082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58101504133409484228339419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9846027063938698880625 : Int) * (1 : Int) * (58101504133409484228339419 : Int) = (9846027063938698880625 : Int) * 5281954921219044020758129 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH5) = N3.frac (9846027063938698880625) (58101504133409484228339419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58101504133409484228339419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (522913537200685358055054771 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 58101504133409484228339419 + (9846027063938698880625 : Int) * 9) * (522913537200685358055054771 : Int) = (58190118376984932518265044 : Int) * 9 * 58101504133409484228339419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH5)) = N3.frac (58190118376984932518265044) (522913537200685358055054771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522913537200685358055054771 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (522913537200685358055054771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (58190118376984932518265044 : Int) * 522913537200685358055054771 = (58190118376984932518265044 : Int) * 522913537200685358055054771 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH5)) = q11EdgeS005G022082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P05LogY ^ 2) 4 1 q11EdgeS005G022082P05LogH5 q11EdgeS005G022082P05LogH4 q11EdgeS005G022082P05LogH5_exact hBridge32
theorem q11EdgeS005G022082P05LogH3_exact : hsum (q11EdgeS005G022082P05LogY ^ 2) 3 3 = q11EdgeS005G022082P05LogH3 := by
  have hBridge1 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge8 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P05LogH3 = N3.frac (307335146839108089690572329975172551721681011454551) (2148226679813835969637984427627933934915397807709357) := by simp only [q11EdgeS005G022082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P05LogH4 = N3.frac (58190118376984932518265044) (522913537200685358055054771) := by simp only [q11EdgeS005G022082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (522913537200685358055054771 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (306889525687690852805426346803990562130771115387051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9846027063938698880625 : Int) * (58190118376984932518265044 : Int) * (306889525687690852805426346803990562130771115387051 : Int) = (63660164488176697877997595883141370129985152500 : Int) * 5281954921219044020758129 * 522913537200685358055054771 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH4) = N3.frac (63660164488176697877997595883141370129985152500) (306889525687690852805426346803990562130771115387051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (306889525687690852805426346803990562130771115387051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2148226679813835969637984427627933934915397807709357 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 306889525687690852805426346803990562130771115387051 + (63660164488176697877997595883141370129985152500 : Int) * 7) * (2148226679813835969637984427627933934915397807709357 : Int) = (307335146839108089690572329975172551721681011454551 : Int) * 7 * 306889525687690852805426346803990562130771115387051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH4)) = N3.frac (307335146839108089690572329975172551721681011454551) (2148226679813835969637984427627933934915397807709357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2148226679813835969637984427627933934915397807709357 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2148226679813835969637984427627933934915397807709357 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (307335146839108089690572329975172551721681011454551 : Int) * 2148226679813835969637984427627933934915397807709357 = (307335146839108089690572329975172551721681011454551 : Int) * 2148226679813835969637984427627933934915397807709357 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH4)) = q11EdgeS005G022082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P05LogY ^ 2) 3 2 q11EdgeS005G022082P05LogH4 q11EdgeS005G022082P05LogH3 q11EdgeS005G022082P05LogH4_exact hBridge32
theorem q11EdgeS005G022082P05LogH2_exact : hsum (q11EdgeS005G022082P05LogY ^ 2) 2 4 = q11EdgeS005G022082P05LogH2 := by
  have hBridge1 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge8 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P05LogH2 = N3.frac (1623138090600589376391916835588531699313646433441337201550237751798548140704) (8104883202383384623687476330701014077242840270453196404099369409611447937895) := by simp only [q11EdgeS005G022082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P05LogH3 = N3.frac (307335146839108089690572329975172551721681011454551) (2148226679813835969637984427627933934915397807709357) := by simp only [q11EdgeS005G022082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2148226679813835969637984427627933934915397807709357 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1620976640476676924737495266140202815448568054090639280819873881922289587579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9846027063938698880625 : Int) * (307335146839108089690572329975172551721681011454551 : Int) * (1620976640476676924737495266140202815448568054090639280819873881922289587579 : Int) = (432290024782490330884313889665776773015675870139584146072773975251710625 : Int) * 5281954921219044020758129 * 2148226679813835969637984427627933934915397807709357 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH3) = N3.frac (432290024782490330884313889665776773015675870139584146072773975251710625) (1620976640476676924737495266140202815448568054090639280819873881922289587579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1620976640476676924737495266140202815448568054090639280819873881922289587579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8104883202383384623687476330701014077242840270453196404099369409611447937895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1620976640476676924737495266140202815448568054090639280819873881922289587579 + (432290024782490330884313889665776773015675870139584146072773975251710625 : Int) * 5) * (8104883202383384623687476330701014077242840270453196404099369409611447937895 : Int) = (1623138090600589376391916835588531699313646433441337201550237751798548140704 : Int) * 5 * 1620976640476676924737495266140202815448568054090639280819873881922289587579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH3)) = N3.frac (1623138090600589376391916835588531699313646433441337201550237751798548140704) (8104883202383384623687476330701014077242840270453196404099369409611447937895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8104883202383384623687476330701014077242840270453196404099369409611447937895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8104883202383384623687476330701014077242840270453196404099369409611447937895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1623138090600589376391916835588531699313646433441337201550237751798548140704 : Int) * 8104883202383384623687476330701014077242840270453196404099369409611447937895 = (1623138090600589376391916835588531699313646433441337201550237751798548140704 : Int) * 8104883202383384623687476330701014077242840270453196404099369409611447937895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH3)) = q11EdgeS005G022082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P05LogY ^ 2) 2 3 q11EdgeS005G022082P05LogH3 q11EdgeS005G022082P05LogH2 q11EdgeS005G022082P05LogH3_exact hBridge32
theorem q11EdgeS005G022082P05LogH1_exact : hsum (q11EdgeS005G022082P05LogY ^ 2) 1 5 = q11EdgeS005G022082P05LogH1 := by
  have hBridge1 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge8 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P05LogH1 = N3.frac (8571514420288034621328846191230670563364495665549090529425570727892781461083790829109828322201355691) (25685776630040690127688125550521389835291753937926673798341696863817560295053739994062929130965039073) := by simp only [q11EdgeS005G022082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P05LogH2 = N3.frac (1623138090600589376391916835588531699313646433441337201550237751798548140704) (8104883202383384623687476330701014077242840270453196404099369409611447937895) := by simp only [q11EdgeS005G022082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8104883202383384623687476330701014077242840270453196404099369409611447937895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8561925543346896709229375183507129945097251312642224599447232287939186765017913331354309710321679691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9846027063938698880625 : Int) * (1623138090600589376391916835588531699313646433441337201550237751798548140704 : Int) * (8561925543346896709229375183507129945097251312642224599447232287939186765017913331354309710321679691 : Int) = (3196292313712637366490335907846872755748117635621976659446146651198232021959165918506203959892000 : Int) * 5281954921219044020758129 * 8104883202383384623687476330701014077242840270453196404099369409611447937895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH2) = N3.frac (3196292313712637366490335907846872755748117635621976659446146651198232021959165918506203959892000) (8561925543346896709229375183507129945097251312642224599447232287939186765017913331354309710321679691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8561925543346896709229375183507129945097251312642224599447232287939186765017913331354309710321679691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25685776630040690127688125550521389835291753937926673798341696863817560295053739994062929130965039073 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8561925543346896709229375183507129945097251312642224599447232287939186765017913331354309710321679691 + (3196292313712637366490335907846872755748117635621976659446146651198232021959165918506203959892000 : Int) * 3) * (25685776630040690127688125550521389835291753937926673798341696863817560295053739994062929130965039073 : Int) = (8571514420288034621328846191230670563364495665549090529425570727892781461083790829109828322201355691 : Int) * 3 * 8561925543346896709229375183507129945097251312642224599447232287939186765017913331354309710321679691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH2)) = N3.frac (8571514420288034621328846191230670563364495665549090529425570727892781461083790829109828322201355691) (25685776630040690127688125550521389835291753937926673798341696863817560295053739994062929130965039073) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25685776630040690127688125550521389835291753937926673798341696863817560295053739994062929130965039073 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25685776630040690127688125550521389835291753937926673798341696863817560295053739994062929130965039073 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8571514420288034621328846191230670563364495665549090529425570727892781461083790829109828322201355691 : Int) * 25685776630040690127688125550521389835291753937926673798341696863817560295053739994062929130965039073 = (8571514420288034621328846191230670563364495665549090529425570727892781461083790829109828322201355691 : Int) * 25685776630040690127688125550521389835291753937926673798341696863817560295053739994062929130965039073 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH2)) = q11EdgeS005G022082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P05LogY ^ 2) 1 4 q11EdgeS005G022082P05LogH2 q11EdgeS005G022082P05LogH1 q11EdgeS005G022082P05LogH2_exact hBridge32
theorem q11EdgeS005G022082P05LogH0_exact : hsum (q11EdgeS005G022082P05LogY ^ 2) 0 6 = q11EdgeS005G022082P05LogH0 := by
  have hBridge1 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge8 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P05LogH0 = N3.frac (45251836546445877418548660328417357379418634583319646182829919455814095616167665860873961161516151352250120890030795580253764) (45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139) := by simp only [q11EdgeS005G022082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P05LogH1 = N3.frac (8571514420288034621328846191230670563364495665549090529425570727892781461083790829109828322201355691) (25685776630040690127688125550521389835291753937926673798341696863817560295053739994062929130965039073) := by simp only [q11EdgeS005G022082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25685776630040690127688125550521389835291753937926673798341696863817560295053739994062929130965039073 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9846027063938698880625 : Int) * (8571514420288034621328846191230670563364495665549090529425570727892781461083790829109828322201355691 : Int) * (45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139 : Int) = (28131787653698938709423400170181429770751768601780310774293254295670502364900135412194561436765156126703799985333057795625 : Int) * 5281954921219044020758129 * 25685776630040690127688125550521389835291753937926673798341696863817560295053739994062929130965039073 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH1) = N3.frac (28131787653698938709423400170181429770751768601780310774293254295670502364900135412194561436765156126703799985333057795625) (45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139 + (28131787653698938709423400170181429770751768601780310774293254295670502364900135412194561436765156126703799985333057795625 : Int) * 1) * (45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139 : Int) = (45251836546445877418548660328417357379418634583319646182829919455814095616167665860873961161516151352250120890030795580253764 : Int) * 1 * 45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH1)) = N3.frac (45251836546445877418548660328417357379418634583319646182829919455814095616167665860873961161516151352250120890030795580253764) (45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45251836546445877418548660328417357379418634583319646182829919455814095616167665860873961161516151352250120890030795580253764 : Int) * 45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139 = (45251836546445877418548660328417357379418634583319646182829919455814095616167665860873961161516151352250120890030795580253764 : Int) * 45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P05LogY ^ 2) * q11EdgeS005G022082P05LogH1)) = q11EdgeS005G022082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P05LogY ^ 2) 0 5 q11EdgeS005G022082P05LogH1 q11EdgeS005G022082P05LogH0 q11EdgeS005G022082P05LogH1_exact hBridge32
theorem q11EdgeS005G022082P05LogP0_exact : (q11EdgeS005G022082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P05LogP0 := by
  have hBridge1 : q11EdgeS005G022082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082P05LogP1_exact : (q11EdgeS005G022082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P05LogP1 := by
  have hBridge1 : q11EdgeS005G022082P05LogP1 = N3.frac (9846027063938698880625) (5281954921219044020758129) := by simp only [q11EdgeS005G022082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge10 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9846027063938698880625 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 1 * 5281954921219044020758129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P05LogP0 * (q11EdgeS005G022082P05LogY ^ 2)) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9846027063938698880625 : Int) * 5281954921219044020758129 = (9846027063938698880625 : Int) * 5281954921219044020758129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P05LogP0 * (q11EdgeS005G022082P05LogY ^ 2)) = q11EdgeS005G022082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P05LogY ^ 2) 0 q11EdgeS005G022082P05LogP0 q11EdgeS005G022082P05LogP1 q11EdgeS005G022082P05LogP0_exact hBridge19
theorem q11EdgeS005G022082P05LogP2_exact : (q11EdgeS005G022082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P05LogP2 := by
  have hBridge1 : q11EdgeS005G022082P05LogP2 = N3.frac (96944248943813315135164268297236628000390625) (27899047789790077527766031527635505648251919580641) := by simp only [q11EdgeS005G022082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P05LogP1 = N3.frac (9846027063938698880625) (5281954921219044020758129) := by simp only [q11EdgeS005G022082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge10 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge9.trans hBridge8
  have hInt11 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (27899047789790077527766031527635505648251919580641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9846027063938698880625 : Int) * (9846027063938698880625 : Int) * (27899047789790077527766031527635505648251919580641 : Int) = (96944248943813315135164268297236628000390625 : Int) * 5281954921219044020758129 * 5281954921219044020758129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P05LogP1 * (q11EdgeS005G022082P05LogY ^ 2)) = N3.frac (96944248943813315135164268297236628000390625) (27899047789790077527766031527635505648251919580641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27899047789790077527766031527635505648251919580641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (27899047789790077527766031527635505648251919580641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (96944248943813315135164268297236628000390625 : Int) * 27899047789790077527766031527635505648251919580641 = (96944248943813315135164268297236628000390625 : Int) * 27899047789790077527766031527635505648251919580641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P05LogP1 * (q11EdgeS005G022082P05LogY ^ 2)) = q11EdgeS005G022082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P05LogY ^ 2) 1 q11EdgeS005G022082P05LogP1 q11EdgeS005G022082P05LogP2 q11EdgeS005G022082P05LogP1_exact hBridge19
theorem q11EdgeS005G022082P05LogP3_exact : (q11EdgeS005G022082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P05LogP3 := by
  have hBridge1 : q11EdgeS005G022082P05LogP3 = N3.frac (954515698793996525207163786041533836632822865806200586750244140625) (147361512770606993157954115103654801404415277644603570983624898356571780689) := by simp only [q11EdgeS005G022082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P05LogP2 = N3.frac (96944248943813315135164268297236628000390625) (27899047789790077527766031527635505648251919580641) := by simp only [q11EdgeS005G022082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge10 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge9.trans hBridge8
  have hInt11 : (27899047789790077527766031527635505648251919580641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (147361512770606993157954115103654801404415277644603570983624898356571780689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (96944248943813315135164268297236628000390625 : Int) * (9846027063938698880625 : Int) * (147361512770606993157954115103654801404415277644603570983624898356571780689 : Int) = (954515698793996525207163786041533836632822865806200586750244140625 : Int) * 27899047789790077527766031527635505648251919580641 * 5281954921219044020758129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P05LogP2 * (q11EdgeS005G022082P05LogY ^ 2)) = N3.frac (954515698793996525207163786041533836632822865806200586750244140625) (147361512770606993157954115103654801404415277644603570983624898356571780689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147361512770606993157954115103654801404415277644603570983624898356571780689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (147361512770606993157954115103654801404415277644603570983624898356571780689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (954515698793996525207163786041533836632822865806200586750244140625 : Int) * 147361512770606993157954115103654801404415277644603570983624898356571780689 = (954515698793996525207163786041533836632822865806200586750244140625 : Int) * 147361512770606993157954115103654801404415277644603570983624898356571780689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P05LogP2 * (q11EdgeS005G022082P05LogY ^ 2)) = q11EdgeS005G022082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P05LogY ^ 2) 2 q11EdgeS005G022082P05LogP2 q11EdgeS005G022082P05LogP3 q11EdgeS005G022082P05LogP2_exact hBridge19
theorem q11EdgeS005G022082P05LogP4_exact : (q11EdgeS005G022082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P05LogP4 := by
  have hBridge1 : q11EdgeS005G022082P05LogP4 = N3.frac (9398187403280049067114610519520588039705219543018360733615568109417600115625152587890625) (778356867576990609929943198500648176827022846603838599949748389812653342274355757395846337301970881) := by simp only [q11EdgeS005G022082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P05LogP3 = N3.frac (954515698793996525207163786041533836632822865806200586750244140625) (147361512770606993157954115103654801404415277644603570983624898356571780689) := by simp only [q11EdgeS005G022082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge10 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge9.trans hBridge8
  have hInt11 : (147361512770606993157954115103654801404415277644603570983624898356571780689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (778356867576990609929943198500648176827022846603838599949748389812653342274355757395846337301970881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (954515698793996525207163786041533836632822865806200586750244140625 : Int) * (9846027063938698880625 : Int) * (778356867576990609929943198500648176827022846603838599949748389812653342274355757395846337301970881 : Int) = (9398187403280049067114610519520588039705219543018360733615568109417600115625152587890625 : Int) * 147361512770606993157954115103654801404415277644603570983624898356571780689 * 5281954921219044020758129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P05LogP3 * (q11EdgeS005G022082P05LogY ^ 2)) = N3.frac (9398187403280049067114610519520588039705219543018360733615568109417600115625152587890625) (778356867576990609929943198500648176827022846603838599949748389812653342274355757395846337301970881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (778356867576990609929943198500648176827022846603838599949748389812653342274355757395846337301970881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (778356867576990609929943198500648176827022846603838599949748389812653342274355757395846337301970881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9398187403280049067114610519520588039705219543018360733615568109417600115625152587890625 : Int) * 778356867576990609929943198500648176827022846603838599949748389812653342274355757395846337301970881 = (9398187403280049067114610519520588039705219543018360733615568109417600115625152587890625 : Int) * 778356867576990609929943198500648176827022846603838599949748389812653342274355757395846337301970881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P05LogP3 * (q11EdgeS005G022082P05LogY ^ 2)) = q11EdgeS005G022082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P05LogY ^ 2) 3 q11EdgeS005G022082P05LogP3 q11EdgeS005G022082P05LogP4 q11EdgeS005G022082P05LogP3_exact hBridge19
theorem q11EdgeS005G022082P05LogP5_exact : (q11EdgeS005G022082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P05LogP5 := by
  have hBridge1 : q11EdgeS005G022082P05LogP5 = N3.frac (92534807524663126078141316010599760017868535867428325129076626697912823500340930293086781140332126617431640625) (4111245887162925316349021538931561449967989346792533261095966018319856828527524156860160600007216926920310644549587502041649) := by simp only [q11EdgeS005G022082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P05LogP4 = N3.frac (9398187403280049067114610519520588039705219543018360733615568109417600115625152587890625) (778356867576990609929943198500648176827022846603838599949748389812653342274355757395846337301970881) := by simp only [q11EdgeS005G022082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge10 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge9.trans hBridge8
  have hInt11 : (778356867576990609929943198500648176827022846603838599949748389812653342274355757395846337301970881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4111245887162925316349021538931561449967989346792533261095966018319856828527524156860160600007216926920310644549587502041649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9398187403280049067114610519520588039705219543018360733615568109417600115625152587890625 : Int) * (9846027063938698880625 : Int) * (4111245887162925316349021538931561449967989346792533261095966018319856828527524156860160600007216926920310644549587502041649 : Int) = (92534807524663126078141316010599760017868535867428325129076626697912823500340930293086781140332126617431640625 : Int) * 778356867576990609929943198500648176827022846603838599949748389812653342274355757395846337301970881 * 5281954921219044020758129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P05LogP4 * (q11EdgeS005G022082P05LogY ^ 2)) = N3.frac (92534807524663126078141316010599760017868535867428325129076626697912823500340930293086781140332126617431640625) (4111245887162925316349021538931561449967989346792533261095966018319856828527524156860160600007216926920310644549587502041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4111245887162925316349021538931561449967989346792533261095966018319856828527524156860160600007216926920310644549587502041649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4111245887162925316349021538931561449967989346792533261095966018319856828527524156860160600007216926920310644549587502041649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (92534807524663126078141316010599760017868535867428325129076626697912823500340930293086781140332126617431640625 : Int) * 4111245887162925316349021538931561449967989346792533261095966018319856828527524156860160600007216926920310644549587502041649 = (92534807524663126078141316010599760017868535867428325129076626697912823500340930293086781140332126617431640625 : Int) * 4111245887162925316349021538931561449967989346792533261095966018319856828527524156860160600007216926920310644549587502041649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P05LogP4 * (q11EdgeS005G022082P05LogY ^ 2)) = q11EdgeS005G022082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P05LogY ^ 2) 4 q11EdgeS005G022082P05LogP4 q11EdgeS005G022082P05LogP5 q11EdgeS005G022082P05LogP4_exact hBridge19
theorem q11EdgeS005G022082P05LogP6_exact : (q11EdgeS005G022082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P05LogP6 := by
  have hBridge1 : q11EdgeS005G022082P05LogP6 = N3.frac (911100219244191499565811553708564931616953353090552294050814066864480773920280946835932194487259834115988709442749083042144775390625) (21715415446041767932894684360536356890984839697933059632843407950701990378594008111321835499578935599848661704034917959749086406935424227724313314721) := by simp only [q11EdgeS005G022082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P05LogP5 = N3.frac (92534807524663126078141316010599760017868535867428325129076626697912823500340930293086781140332126617431640625) (4111245887162925316349021538931561449967989346792533261095966018319856828527524156860160600007216926920310644549587502041649) := by simp only [q11EdgeS005G022082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge10 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge9.trans hBridge8
  have hInt11 : (4111245887162925316349021538931561449967989346792533261095966018319856828527524156860160600007216926920310644549587502041649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21715415446041767932894684360536356890984839697933059632843407950701990378594008111321835499578935599848661704034917959749086406935424227724313314721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (92534807524663126078141316010599760017868535867428325129076626697912823500340930293086781140332126617431640625 : Int) * (9846027063938698880625 : Int) * (21715415446041767932894684360536356890984839697933059632843407950701990378594008111321835499578935599848661704034917959749086406935424227724313314721 : Int) = (911100219244191499565811553708564931616953353090552294050814066864480773920280946835932194487259834115988709442749083042144775390625 : Int) * 4111245887162925316349021538931561449967989346792533261095966018319856828527524156860160600007216926920310644549587502041649 * 5281954921219044020758129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P05LogP5 * (q11EdgeS005G022082P05LogY ^ 2)) = N3.frac (911100219244191499565811553708564931616953353090552294050814066864480773920280946835932194487259834115988709442749083042144775390625) (21715415446041767932894684360536356890984839697933059632843407950701990378594008111321835499578935599848661704034917959749086406935424227724313314721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21715415446041767932894684360536356890984839697933059632843407950701990378594008111321835499578935599848661704034917959749086406935424227724313314721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21715415446041767932894684360536356890984839697933059632843407950701990378594008111321835499578935599848661704034917959749086406935424227724313314721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (911100219244191499565811553708564931616953353090552294050814066864480773920280946835932194487259834115988709442749083042144775390625 : Int) * 21715415446041767932894684360536356890984839697933059632843407950701990378594008111321835499578935599848661704034917959749086406935424227724313314721 = (911100219244191499565811553708564931616953353090552294050814066864480773920280946835932194487259834115988709442749083042144775390625 : Int) * 21715415446041767932894684360536356890984839697933059632843407950701990378594008111321835499578935599848661704034917959749086406935424227724313314721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P05LogP5 * (q11EdgeS005G022082P05LogY ^ 2)) = q11EdgeS005G022082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P05LogY ^ 2) 5 q11EdgeS005G022082P05LogP5 q11EdgeS005G022082P05LogP6 q11EdgeS005G022082P05LogP5_exact hBridge19
def q11EdgeS005G022082P05LogPositive : QI := ⟨((47501034337 : Rat) / 549755813888), ((23750517169 : Rat) / 274877906944)⟩
theorem q11EdgeS005G022082P05LogPositive_exact : logPos q11EdgeS005G022082P05LogArgument q11EdgeS005G022082P05LogK = q11EdgeS005G022082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082P05LogArgument q11EdgeS005G022082P05LogK q11EdgeS005G022082P05LogDown q11EdgeS005G022082P05LogUp q11EdgeS005G022082P05LogY q11EdgeS005G022082P05LogH0 q11EdgeS005G022082P05LogP6 q11EdgeS005G022082P05LogPositive
    q11EdgeS005G022082P05LogDown_exact q11EdgeS005G022082P05LogUp_exact q11EdgeS005G022082P05LogY_exact q11EdgeS005G022082P05LogH0_exact q11EdgeS005G022082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P05LogDown = N3.frac (1198738776601) (1099511627776) := by simp only [q11EdgeS005G022082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P05LogUp = N3.frac (599369388301) (549755813888) := by simp only [q11EdgeS005G022082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P05LogY = N3.frac (99227148825) (2298250404377) := by simp only [q11EdgeS005G022082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082P05LogH0 = N3.frac (45251836546445877418548660328417357379418634583319646182829919455814095616167665860873961161516151352250120890030795580253764) (45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139) := by simp only [q11EdgeS005G022082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P05LogP6 = N3.frac (911100219244191499565811553708564931616953353090552294050814066864480773920280946835932194487259834115988709442749083042144775390625) (21715415446041767932894684360536356890984839697933059632843407950701990378594008111321835499578935599848661704034917959749086406935424227724313314721) := by simp only [q11EdgeS005G022082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1198738776601 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2298250404377 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2298250404377 ≤ (99227148825 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G022082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (99227148825 : Int) * (45251836546445877418548660328417357379418634583319646182829919455814095616167665860873961161516151352250120890030795580253764 : Int) * (103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403 : Int) = (4490210719598759103418034733912242497400784845777350394330007577504828277238249056529812288741033012870947744179327211874992471694427300 : Int) * 2298250404377 * 45223704758792178479839236928247175949647882814717865872055626201518425113802765725461766600079386196123417090045462522458139 := by decide +kernel
  have hBridge21 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogH0) = N3.frac (4490210719598759103418034733912242497400784845777350394330007577504828277238249056529812288741033012870947744179327211874992471694427300) (103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (4490210719598759103418034733912242497400784845777350394330007577504828277238249056529812288741033012870947744179327211874992471694427300 : Int) * (103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403 : Int) = (8980421439197518206836069467824484994801569691554700788660015155009656554476498113059624577482066025741895488358654423749984943388854600 : Int) * 1 * 103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogH0)) = N3.frac (8980421439197518206836069467824484994801569691554700788660015155009656554476498113059624577482066025741895488358654423749984943388854600) (103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (21715415446041767932894684360536356890984839697933059632843407950701990378594008111321835499578935599848661704034917959749086406935424227724313314721 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (49907462330080044975807199731756459885316298341551176832259217473019626268622442466554626468897162555583427821300524093521357644195652708693446010032183516933817 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (99227148825 : Int) * (911100219244191499565811553708564931616953353090552294050814066864480773920280946835932194487259834115988709442749083042144775390625 : Int) * (49907462330080044975807199731756459885316298341551176832259217473019626268622442466554626468897162555583427821300524093521357644195652708693446010032183516933817 : Int) = (90405877049433518944216705921744253146731378260199006183225289525165334860138896197500956719996176126272023983895346080155183374881744384765625 : Int) * 2298250404377 * 21715415446041767932894684360536356890984839697933059632843407950701990378594008111321835499578935599848661704034917959749086406935424227724313314721 := by decide +kernel
  have hBridge31 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogP6) = N3.frac (90405877049433518944216705921744253146731378260199006183225289525165334860138896197500956719996176126272023983895346080155183374881744384765625) (49907462330080044975807199731756459885316298341551176832259217473019626268622442466554626468897162555583427821300524093521357644195652708693446010032183516933817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2298250404377 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (99227148825 : Int) * (99227148825 : Int) * (5281954921219044020758129 : Int) = (9846027063938698880625 : Int) * 2298250404377 * 2298250404377 := by decide +kernel
  have hBridge36 : (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) = N3.frac (9846027063938698880625) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G022082P05LogY ^ 2) = (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogY) := pow_two q11EdgeS005G022082P05LogY
  have hBridge38 : (q11EdgeS005G022082P05LogY ^ 2) = N3.frac (9846027063938698880625) (5281954921219044020758129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5281954921219044020758129 - (9846027063938698880625 : Int) * 1) * (5281954921219044020758129 : Int) = (5272108894155105321877504 : Int) * 1 * 5281954921219044020758129 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G022082P05LogY ^ 2)) = N3.frac (5272108894155105321877504) (5281954921219044020758129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49907462330080044975807199731756459885316298341551176832259217473019626268622442466554626468897162555583427821300524093521357644195652708693446010032183516933817 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5281954921219044020758129 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (49814430444703586806943443429278876614352903984034706250273863689473064441825181694876548385337524958804205924832666561831232096614213248358029280910352624648192 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5272108894155105321877504 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (90405877049433518944216705921744253146731378260199006183225289525165334860138896197500956719996176126272023983895346080155183374881744384765625 : Int) * 5281954921219044020758129 * (49814430444703586806943443429278876614352903984034706250273863689473064441825181694876548385337524958804205924832666561831232096614213248358029280910352624648192 : Int) = (90405877049433518944216705921744253146731378260199006183225289525165334860138896197500956719996176126272023983895346080155183374881744384765625 : Int) * 49907462330080044975807199731756459885316298341551176832259217473019626268622442466554626468897162555583427821300524093521357644195652708693446010032183516933817 * (5272108894155105321877504 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogP6) / ((1 : Rat) - (q11EdgeS005G022082P05LogY ^ 2))) = N3.frac (90405877049433518944216705921744253146731378260199006183225289525165334860138896197500956719996176126272023983895346080155183374881744384765625) (49814430444703586806943443429278876614352903984034706250273863689473064441825181694876548385337524958804205924832666561831232096614213248358029280910352624648192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49814430444703586806943443429278876614352903984034706250273863689473064441825181694876548385337524958804205924832666561831232096614213248358029280910352624648192 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (24907215222351793403471721714639438307176451992017353125136931844736532220912590847438274192668762479402102962416333280915616048307106624179014640455176312324096 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (90405877049433518944216705921744253146731378260199006183225289525165334860138896197500956719996176126272023983895346080155183374881744384765625 : Int) * (24907215222351793403471721714639438307176451992017353125136931844736532220912590847438274192668762479402102962416333280915616048307106624179014640455176312324096 : Int) = (90405877049433518944216705921744253146731378260199006183225289525165334860138896197500956719996176126272023983895346080155183374881744384765625 : Int) * 1 * 49814430444703586806943443429278876614352903984034706250273863689473064441825181694876548385337524958804205924832666561831232096614213248358029280910352624648192 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogP6) / ((1 : Rat) - (q11EdgeS005G022082P05LogY ^ 2)))) = N3.frac (90405877049433518944216705921744253146731378260199006183225289525165334860138896197500956719996176126272023983895346080155183374881744384765625) (24907215222351793403471721714639438307176451992017353125136931844736532220912590847438274192668762479402102962416333280915616048307106624179014640455176312324096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G022082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G022082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G022082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G022082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((599369388301 : Int) * 1099511627776 - (1198738776601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G022082P05LogUp - q11EdgeS005G022082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1198738776601 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1198738776601 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1198738776601 : Int) = (1 : Int) * 1099511627776 * (1198738776601 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G022082P05LogUp - q11EdgeS005G022082P05LogDown) / q11EdgeS005G022082P05LogDown) = N3.frac (1) (1198738776601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (24907215222351793403471721714639438307176451992017353125136931844736532220912590847438274192668762479402102962416333280915616048307106624179014640455176312324096 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((8980421439197518206836069467824484994801569691554700788660015155009656554476498113059624577482066025741895488358654423749984943388854600 : Int) * 24907215222351793403471721714639438307176451992017353125136931844736532220912590847438274192668762479402102962416333280915616048307106624179014640455176312324096 - (90405877049433518944216705921744253146731378260199006183225289525165334860138896197500956719996176126272023983895346080155183374881744384765625 : Int) * 103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403) * (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Int) = (23672879871427212564990223566119064682526031638352521583251888991012571958559763569380961128074914218610075170291487250031574961424668601783290030460221801037325 : Int) * 103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403 * 24907215222351793403471721714639438307176451992017353125136931844736532220912590847438274192668762479402102962416333280915616048307106624179014640455176312324096 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogP6) / ((1 : Rat) - (q11EdgeS005G022082P05LogY ^ 2))))) = N3.frac (23672879871427212564990223566119064682526031638352521583251888991012571958559763569380961128074914218610075170291487250031574961424668601783290030460221801037325) (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G022082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((23672879871427212564990223566119064682526031638352521583251888991012571958559763569380961128074914218610075170291487250031574961424668601783290030460221801037325 : Int) * 1 + (0 : Int) * 273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056) * (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Int) = (23672879871427212564990223566119064682526031638352521583251888991012571958559763569380961128074914218610075170291487250031574961424668601783290030460221801037325 : Int) * 273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogP6) / ((1 : Rat) - (q11EdgeS005G022082P05LogY ^ 2))))) + ((q11EdgeS005G022082P05LogK : Rat) * L2.lo)) = N3.frac (23672879871427212564990223566119064682526031638352521583251888991012571958559763569380961128074914218610075170291487250031574961424668601783290030460221801037325) (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (24907215222351793403471721714639438307176451992017353125136931844736532220912590847438274192668762479402102962416333280915616048307106624179014640455176312324096 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((8980421439197518206836069467824484994801569691554700788660015155009656554476498113059624577482066025741895488358654423749984943388854600 : Int) * 24907215222351793403471721714639438307176451992017353125136931844736532220912590847438274192668762479402102962416333280915616048307106624179014640455176312324096 + (90405877049433518944216705921744253146731378260199006183225289525165334860138896197500956719996176126272023983895346080155183374881744384765625 : Int) * 103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403) * (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Int) = (23672879871427214553919518653656481455293561916726090811342210715390707989516133123018328051130630563631123010207362028016102607122282365197324277858598265881075 : Int) * 103935397749320183437395283412295183460086515669687244207618290661877677009213398572763500853685241765542595156996016863553416400804874403 * 24907215222351793403471721714639438307176451992017353125136931844736532220912590847438274192668762479402102962416333280915616048307106624179014640455176312324096 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogP6) / ((1 : Rat) - (q11EdgeS005G022082P05LogY ^ 2))))) = N3.frac (23672879871427214553919518653656481455293561916726090811342210715390707989516133123018328051130630563631123010207362028016102607122282365197324277858598265881075) (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1198738776601 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((23672879871427214553919518653656481455293561916726090811342210715390707989516133123018328051130630563631123010207362028016102607122282365197324277858598265881075 : Int) * 1198738776601 + (1 : Int) * 273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056) * (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Int) = (23672879871655770910645320737033804261401956974522899364881742620629792017647556773172323641558807107635754661771321705913966736674270291106074083241393798316531 : Int) * 273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 * 1198738776601 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogP6) / ((1 : Rat) - (q11EdgeS005G022082P05LogY ^ 2))))) + ((q11EdgeS005G022082P05LogUp - q11EdgeS005G022082P05LogDown) / q11EdgeS005G022082P05LogDown)) = N3.frac (23672879871655770910645320737033804261401956974522899364881742620629792017647556773172323641558807107635754661771321705913966736674270291106074083241393798316531) (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G022082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((23672879871655770910645320737033804261401956974522899364881742620629792017647556773172323641558807107635754661771321705913966736674270291106074083241393798316531 : Int) * 1 + (0 : Int) * 273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056) * (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Int) = (23672879871655770910645320737033804261401956974522899364881742620629792017647556773172323641558807107635754661771321705913966736674270291106074083241393798316531 : Int) * 273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogP6) / ((1 : Rat) - (q11EdgeS005G022082P05LogY ^ 2))))) + ((q11EdgeS005G022082P05LogUp - q11EdgeS005G022082P05LogDown) / q11EdgeS005G022082P05LogDown)) + ((q11EdgeS005G022082P05LogK : Rat) * L2.hi)) = N3.frac (23672879871655770910645320737033804261401956974522899364881742620629792017647556773172323641558807107635754661771321705913966736674270291106074083241393798316531) (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Nat) := by decide +kernel
  have hInt113 : (95002068674 : Int) * 273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 ≤ (23672879871427212564990223566119064682526031638352521583251888991012571958559763569380961128074914218610075170291487250031574961424668601783290030460221801037325 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (23672879871427212564990223566119064682526031638352521583251888991012571958559763569380961128074914218610075170291487250031574961424668601783290030460221801037325 : Int) * 1099511627776 < ((95002068674 : Int)+1) * 273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogP6) / ((1 : Rat) - (q11EdgeS005G022082P05LogY ^ 2))))) + ((q11EdgeS005G022082P05LogK : Rat) * L2.lo))) = N3.frac (95002068674) 1099511627776 := root129_rdn_cert (95002068674 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 : Nat) := by decide +kernel
  have hInt117 : ((95002068676 : Int)-1) * 273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 < (23672879871655770910645320737033804261401956974522899364881742620629792017647556773172323641558807107635754661771321705913966736674270291106074083241393798316531 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (23672879871655770910645320737033804261401956974522899364881742620629792017647556773172323641558807107635754661771321705913966736674270291106074083241393798316531 : Int) * 1099511627776 ≤ (95002068676 : Int) * 273979367445869727438188938861033821378940971912190884376506250292101854430038499321821016119356387273423132586579666090071776531378172865969161045006939435565056 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogP6) / ((1 : Rat) - (q11EdgeS005G022082P05LogY ^ 2))))) + ((q11EdgeS005G022082P05LogUp - q11EdgeS005G022082P05LogDown) / q11EdgeS005G022082P05LogDown)) + ((q11EdgeS005G022082P05LogK : Rat) * L2.hi))) = N3.frac (95002068676) 1099511627776 := root129_rup_cert (95002068676 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G022082P05LogPositive.lo = N3.frac (47501034337) (549755813888) := by simp only [q11EdgeS005G022082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G022082P05LogPositive.hi = N3.frac (23750517169) (274877906944) := by simp only [q11EdgeS005G022082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (95002068674 : Int) * 549755813888 = (47501034337 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogP6) / ((1 : Rat) - (q11EdgeS005G022082P05LogY ^ 2))))) + ((q11EdgeS005G022082P05LogK : Rat) * L2.lo))) = q11EdgeS005G022082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (95002068676 : Int) * 274877906944 = (23750517169 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G022082P05LogY * q11EdgeS005G022082P05LogP6) / ((1 : Rat) - (q11EdgeS005G022082P05LogY ^ 2))))) + ((q11EdgeS005G022082P05LogUp - q11EdgeS005G022082P05LogDown) / q11EdgeS005G022082P05LogDown)) + ((q11EdgeS005G022082P05LogK : Rat) * L2.hi))) = q11EdgeS005G022082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G022082P05LogValue : QI := ⟨((47501034337 : Rat) / 549755813888), ((23750517169 : Rat) / 274877906944)⟩
theorem q11EdgeS005G022082P05LogValue_exact : logI q11EdgeS005G022082P05LogArgument = q11EdgeS005G022082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082P05LogArgument q11EdgeS005G022082P05LogK q11EdgeS005G022082P05LogPositive q11EdgeS005G022082P05LogValue q11EdgeS005G022082P05LogK_exact q11EdgeS005G022082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P05LogArgument = N3.frac (885112713616483577729290296241012248962809) (811846366789584419021874424130533506250000) := by simp only [q11EdgeS005G022082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (811846366789584419021874424130533506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 811846366789584419021874424130533506250000 < (885112713616483577729290296241012248962809 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P05LogPositive.lo = N3.frac (47501034337) (549755813888) := by simp only [q11EdgeS005G022082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082P05LogPositive.hi = N3.frac (23750517169) (274877906944) := by simp only [q11EdgeS005G022082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082P05LogValue.lo = N3.frac (47501034337) (549755813888) := by simp only [q11EdgeS005G022082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082P05LogValue.hi = N3.frac (23750517169) (274877906944) := by simp only [q11EdgeS005G022082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (47501034337 : Int) * 549755813888 = (47501034337 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P05LogPositive.lo = q11EdgeS005G022082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (23750517169 : Int) * 274877906944 = (23750517169 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082P05LogPositive.hi = q11EdgeS005G022082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082P05AtanMagnitude : Rat := ((524262259868427839947 : Rat) / 781192547643750000000)
def q11EdgeS005G022082P05AtanReduced : Rat := ((524262259868427839947 : Rat) / 781192547643750000000)
def q11EdgeS005G022082P05AtanRatio : Rat := ((-246528603457538640212 : Rat) / 4697556970180283519841)
def q11EdgeS005G022082P05AtanDown : Rat := ((-1803205021 : Rat) / 34359738368)
def q11EdgeS005G022082P05AtanUp : Rat := ((-57702560671 : Rat) / 1099511627776)
def q11EdgeS005G022082P05AtanIndex : Nat := 3
theorem q11EdgeS005G022082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082P05AtanArgument = q11EdgeS005G022082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082P05AtanArgument = N3.frac (-524262259868427839947) (781192547643750000000) := by simp only [q11EdgeS005G022082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (781192547643750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-524262259868427839947 : Int) * 1 < (0 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G022082P05AtanArgument) = N3.frac (524262259868427839947) (781192547643750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-524262259868427839947) (781192547643750000000))
  have hBridge8 : q11EdgeS005G022082P05AtanMagnitude = N3.frac (524262259868427839947) (781192547643750000000) := by simp only [q11EdgeS005G022082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (524262259868427839947 : Int) * 781192547643750000000 = (524262259868427839947 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G022082P05AtanArgument) = q11EdgeS005G022082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G022082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082P05AtanMagnitude = q11EdgeS005G022082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G022082P05AtanMagnitude = N3.frac (524262259868427839947) (781192547643750000000) := by simp only [q11EdgeS005G022082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (781192547643750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (524262259868427839947 : Int) * 1 ≤ (1 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082P05AtanReduced = N3.frac (524262259868427839947) (781192547643750000000) := by simp only [q11EdgeS005G022082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (524262259868427839947 : Int) * 781192547643750000000 = (524262259868427839947 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082P05AtanMagnitude = q11EdgeS005G022082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082P05AtanIndex_exact : atIdx q11EdgeS005G022082P05AtanReduced = q11EdgeS005G022082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G022082P05AtanReduced = N3.frac (524262259868427839947) (781192547643750000000) := by simp only [q11EdgeS005G022082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (781192547643750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 781192547643750000000 ≤ (524262259868427839947 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (781192547643750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 781192547643750000000 ≤ (524262259868427839947 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (781192547643750000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 781192547643750000000 ≤ (524262259868427839947 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G022082P05AtanIndex]
theorem q11EdgeS005G022082P05AtanRatio_exact : (q11EdgeS005G022082P05AtanReduced - (q11EdgeS005G022082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082P05AtanReduced * ((q11EdgeS005G022082P05AtanIndex : Rat) / 4)) = q11EdgeS005G022082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G022082P05AtanReduced = N3.frac (524262259868427839947) (781192547643750000000) := by simp only [q11EdgeS005G022082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G022082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G022082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G022082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((524262259868427839947 : Int) * 4 - (3 : Int) * 781192547643750000000) * (781192547643750000000 : Int) = (-61632150864384660053 : Int) * 781192547643750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082P05AtanReduced - ((q11EdgeS005G022082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-61632150864384660053) (781192547643750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1041590063525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (524262259868427839947 : Int) * (3 : Int) * (1041590063525000000000 : Int) = (524262259868427839947 : Int) * 781192547643750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P05AtanReduced * ((q11EdgeS005G022082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (524262259868427839947) (1041590063525000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1041590063525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1041590063525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1041590063525000000000 + (524262259868427839947 : Int) * 1) * (1041590063525000000000 : Int) = (1565852323393427839947 : Int) * 1 * 1041590063525000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082P05AtanReduced * ((q11EdgeS005G022082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1565852323393427839947) (1041590063525000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (781192547643750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1041590063525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4697556970180283519841 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1565852323393427839947 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-61632150864384660053 : Int) * 1041590063525000000000 * (4697556970180283519841 : Int) = (-246528603457538640212 : Int) * 781192547643750000000 * (1565852323393427839947 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082P05AtanReduced - ((q11EdgeS005G022082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P05AtanReduced * ((q11EdgeS005G022082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-246528603457538640212) (4697556970180283519841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082P05AtanRatio = N3.frac (-246528603457538640212) (4697556970180283519841) := by simp only [q11EdgeS005G022082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4697556970180283519841 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4697556970180283519841 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-246528603457538640212 : Int) * 4697556970180283519841 = (-246528603457538640212 : Int) * 4697556970180283519841 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082P05AtanReduced - ((q11EdgeS005G022082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P05AtanReduced * ((q11EdgeS005G022082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082P05AtanDown_exact : rdn q11EdgeS005G022082P05AtanRatio = q11EdgeS005G022082P05AtanDown := by
  have hBridge1 : q11EdgeS005G022082P05AtanRatio = N3.frac (-246528603457538640212) (4697556970180283519841) := by simp only [q11EdgeS005G022082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4697556970180283519841 : Nat) := by decide +kernel
  have hInt3 : (-57702560672 : Int) * 4697556970180283519841 ≤ (-246528603457538640212 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-246528603457538640212 : Int) * 1099511627776 < ((-57702560672 : Int)+1) * 4697556970180283519841 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082P05AtanRatio) = N3.frac (-57702560672) 1099511627776 := root129_rdn_cert (-57702560672 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-57702560672 : Int) * 34359738368 = (-1803205021 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082P05AtanRatio) = q11EdgeS005G022082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082P05AtanUp_exact : rup q11EdgeS005G022082P05AtanRatio = q11EdgeS005G022082P05AtanUp := by
  have hBridge1 : q11EdgeS005G022082P05AtanRatio = N3.frac (-246528603457538640212) (4697556970180283519841) := by simp only [q11EdgeS005G022082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4697556970180283519841 : Nat) := by decide +kernel
  have hInt3 : ((-57702560671 : Int)-1) * 4697556970180283519841 < (-246528603457538640212 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-246528603457538640212 : Int) * 1099511627776 ≤ (-57702560671 : Int) * 4697556970180283519841 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082P05AtanRatio) = N3.frac (-57702560671) 1099511627776 := root129_rup_cert (-57702560671 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P05AtanUp = N3.frac (-57702560671) (1099511627776) := by simp only [q11EdgeS005G022082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-57702560671 : Int) * 1099511627776 = (-57702560671 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082P05AtanRatio) = q11EdgeS005G022082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082P05AtanH0 : Rat := ((7939688969492722149268018231822432581434283848371060514676827440225214688328530876960961728254241187934758477 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS005G022082P05AtanH1 : Rat := ((2240081995980251924771226846971467767775683315569721307761206750907182600572969698599963 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS005G022082P05AtanH2 : Rat := ((1138096114429585767241679984035862010832413261249374579932917327037 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS005G022082P05AtanH3 : Rat := ((137690943181111037704407904673780607332117359 : Rat) / (693 * 2 ^ 140))
def q11EdgeS005G022082P05AtanH4 : Rat := ((12957243892761687843695 : Rat) / (99 * 2 ^ 70))
def q11EdgeS005G022082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P05AtanP1 : Rat := ((3251548347759610441 : Rat) / (1 * 2 ^ 70))
def q11EdgeS005G022082P05AtanP2 : Rat := ((10572566657818252557171990076076214481 : Rat) / (1 * 2 ^ 140))
def q11EdgeS005G022082P05AtanP3 : Rat := ((34377211647807285750148326249368812536248889738522996121 : Rat) / (1 * 2 ^ 210))
def q11EdgeS005G022082P05AtanP4 : Rat := ((111779165734010215055592674232635058113287874672186057878764789759114099361 : Rat) / (1 * 2 ^ 280))
def q11EdgeS005G022082P05AtanP5 : Rat := ((363455361656368577822950461163317607452731380710984973811835960402390024445846251051927028201 : Rat) / (1 * 2 ^ 350))
def q11EdgeS005G022082P05AtanP6 : Rat := ((1181792680678136918794564056517107283274344662406065047096123695583130903737098992547350391091334937538581046641 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS005G022082P05AtanH6_exact : hsum (-q11EdgeS005G022082P05AtanDown ^ 2) 6 0 = q11EdgeS005G022082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1803205021 : Int) * (-1803205021 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05AtanDown ^ 2) = (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) := pow_two q11EdgeS005G022082P05AtanDown
  have hBridge8 : (q11EdgeS005G022082P05AtanDown ^ 2) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P05AtanDown ^ 2)) = N3.frac (-3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082P05AtanH5_exact : hsum (-q11EdgeS005G022082P05AtanDown ^ 2) 5 1 = q11EdgeS005G022082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1803205021 : Int) * (-1803205021 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05AtanDown ^ 2) = (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) := pow_two q11EdgeS005G022082P05AtanDown
  have hBridge8 : (q11EdgeS005G022082P05AtanDown ^ 2) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P05AtanDown ^ 2)) = N3.frac (-3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3251548347759610441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH6)) = q11EdgeS005G022082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P05AtanDown ^ 2) 5 0 q11EdgeS005G022082P05AtanH6 q11EdgeS005G022082P05AtanH5 q11EdgeS005G022082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dd73c5c5aa240e32 : q11EdgeS005G022082P05AtanH4 = N3.frac (12957243892761687843695) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanH4_exact : hsum (-q11EdgeS005G022082P05AtanDown ^ 2) 4 2 = q11EdgeS005G022082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1803205021 : Int) * (-1803205021 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05AtanDown ^ 2) = (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) := pow_two q11EdgeS005G022082P05AtanDown
  have hBridge8 : (q11EdgeS005G022082P05AtanDown ^ 2) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P05AtanDown ^ 2)) = N3.frac (-3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P05AtanH4 = N3.frac (12957243892761687843695) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_dd73c5c5aa240e32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3251548347759610441 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-3251548347759610441 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH5) = N3.frac (-3251548347759610441) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-3251548347759610441 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12957243892761687843695 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH5)) = N3.frac (12957243892761687843695) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12957243892761687843695 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12957243892761687843695 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH5)) = q11EdgeS005G022082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P05AtanDown ^ 2) 4 1 q11EdgeS005G022082P05AtanH5 q11EdgeS005G022082P05AtanH4 q11EdgeS005G022082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_68f5397c1adbeed0 : q11EdgeS005G022082P05AtanH3 = N3.frac (137690943181111037704407904673780607332117359) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanH3_exact : hsum (-q11EdgeS005G022082P05AtanDown ^ 2) 3 3 = q11EdgeS005G022082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1803205021 : Int) * (-1803205021 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05AtanDown ^ 2) = (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) := pow_two q11EdgeS005G022082P05AtanDown
  have hBridge8 : (q11EdgeS005G022082P05AtanDown ^ 2) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P05AtanDown ^ 2)) = N3.frac (-3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P05AtanH3 = N3.frac (137690943181111037704407904673780607332117359) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_68f5397c1adbeed0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P05AtanH4 = N3.frac (12957243892761687843695) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_dd73c5c5aa240e32
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3251548347759610441 : Int) * (12957243892761687843695 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-42131104971027569120621734033018498019495 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH4) = N3.frac (-42131104971027569120621734033018498019495) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-42131104971027569120621734033018498019495 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137690943181111037704407904673780607332117359 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH4)) = N3.frac (137690943181111037704407904673780607332117359) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137690943181111037704407904673780607332117359 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137690943181111037704407904673780607332117359 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH4)) = q11EdgeS005G022082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P05AtanDown ^ 2) 3 2 q11EdgeS005G022082P05AtanH4 q11EdgeS005G022082P05AtanH3 q11EdgeS005G022082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ddd4b5a7bd3e0cba : q11EdgeS005G022082P05AtanH2 = N3.frac (1138096114429585767241679984035862010832413261249374579932917327037) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanH2_exact : hsum (-q11EdgeS005G022082P05AtanDown ^ 2) 2 4 = q11EdgeS005G022082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1803205021 : Int) * (-1803205021 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05AtanDown ^ 2) = (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) := pow_two q11EdgeS005G022082P05AtanDown
  have hBridge8 : (q11EdgeS005G022082P05AtanDown ^ 2) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P05AtanDown ^ 2)) = N3.frac (-3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P05AtanH2 = N3.frac (1138096114429585767241679984035862010832413261249374579932917327037) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ddd4b5a7bd3e0cba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P05AtanH3 = N3.frac (137690943181111037704407904673780607332117359) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_68f5397c1adbeed0
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3251548347759610441 : Int) * (137690943181111037704407904673780607332117359 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-447708758802003994342731895276377824124538726939253073533745319 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH3) = N3.frac (-447708758802003994342731895276377824124538726939253073533745319) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-447708758802003994342731895276377824124538726939253073533745319 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1138096114429585767241679984035862010832413261249374579932917327037 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH3)) = N3.frac (1138096114429585767241679984035862010832413261249374579932917327037) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1138096114429585767241679984035862010832413261249374579932917327037 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1138096114429585767241679984035862010832413261249374579932917327037 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH3)) = q11EdgeS005G022082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P05AtanDown ^ 2) 2 3 q11EdgeS005G022082P05AtanH3 q11EdgeS005G022082P05AtanH2 q11EdgeS005G022082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d20f70977b6701a7 : q11EdgeS005G022082P05AtanH1 = N3.frac (2240081995980251924771226846971467767775683315569721307761206750907182600572969698599963) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanH1_exact : hsum (-q11EdgeS005G022082P05AtanDown ^ 2) 1 5 = q11EdgeS005G022082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1803205021 : Int) * (-1803205021 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05AtanDown ^ 2) = (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) := pow_two q11EdgeS005G022082P05AtanDown
  have hBridge8 : (q11EdgeS005G022082P05AtanDown ^ 2) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P05AtanDown ^ 2)) = N3.frac (-3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P05AtanH1 = N3.frac (2240081995980251924771226846971467767775683315569721307761206750907182600572969698599963) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_d20f70977b6701a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P05AtanH2 = N3.frac (1138096114429585767241679984035862010832413261249374579932917327037) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ddd4b5a7bd3e0cba
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3251548347759610441 : Int) * (1138096114429585767241679984035862010832413261249374579932917327037 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-3700574540465152140751655409696569396296583535499839284636582341251848839046116793317 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH2) = N3.frac (-3700574540465152140751655409696569396296583535499839284636582341251848839046116793317) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-3700574540465152140751655409696569396296583535499839284636582341251848839046116793317 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2240081995980251924771226846971467767775683315569721307761206750907182600572969698599963 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH2)) = N3.frac (2240081995980251924771226846971467767775683315569721307761206750907182600572969698599963) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2240081995980251924771226846971467767775683315569721307761206750907182600572969698599963 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2240081995980251924771226846971467767775683315569721307761206750907182600572969698599963 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH2)) = q11EdgeS005G022082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P05AtanDown ^ 2) 1 4 q11EdgeS005G022082P05AtanH2 q11EdgeS005G022082P05AtanH1 q11EdgeS005G022082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7a049e6f00230d91 : q11EdgeS005G022082P05AtanH0 = N3.frac (7939688969492722149268018231822432581434283848371060514676827440225214688328530876960961728254241187934758477) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanH0_exact : hsum (-q11EdgeS005G022082P05AtanDown ^ 2) 0 6 = q11EdgeS005G022082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1803205021 : Int) * (-1803205021 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P05AtanDown ^ 2) = (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) := pow_two q11EdgeS005G022082P05AtanDown
  have hBridge8 : (q11EdgeS005G022082P05AtanDown ^ 2) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P05AtanDown ^ 2)) = N3.frac (-3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P05AtanH0 = N3.frac (7939688969492722149268018231822432581434283848371060514676827440225214688328530876960961728254241187934758477) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_7a049e6f00230d91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P05AtanH1 = N3.frac (2240081995980251924771226846971467767775683315569721307761206750907182600572969698599963) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_d20f70977b6701a7
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3251548347759610441 : Int) * (2240081995980251924771226846971467767775683315569721307761206750907182600572969698599963 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-7283734912875638463476170399298668425813839097033579073917888250473077318068983001652558272344315977013683 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH1) = N3.frac (-7283734912875638463476170399298668425813839097033579073917888250473077318068983001652558272344315977013683) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-7283734912875638463476170399298668425813839097033579073917888250473077318068983001652558272344315977013683 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7939688969492722149268018231822432581434283848371060514676827440225214688328530876960961728254241187934758477 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH1)) = N3.frac (7939688969492722149268018231822432581434283848371060514676827440225214688328530876960961728254241187934758477) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7939688969492722149268018231822432581434283848371060514676827440225214688328530876960961728254241187934758477 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7939688969492722149268018231822432581434283848371060514676827440225214688328530876960961728254241187934758477 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P05AtanDown ^ 2)) * q11EdgeS005G022082P05AtanH1)) = q11EdgeS005G022082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P05AtanDown ^ 2) 0 5 q11EdgeS005G022082P05AtanH1 q11EdgeS005G022082P05AtanH0 q11EdgeS005G022082P05AtanH1_exact hBridge33
theorem q11EdgeS005G022082P05AtanP0_exact : (q11EdgeS005G022082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G022082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eb61b4c92f12155c : q11EdgeS005G022082P05AtanP1 = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanP1_exact : (q11EdgeS005G022082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G022082P05AtanP1 = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_eb61b4c92f12155c
  have hBridge2 : q11EdgeS005G022082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1803205021 : Int) * (-1803205021 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P05AtanDown ^ 2) = (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) := pow_two q11EdgeS005G022082P05AtanDown
  have hBridge10 : (q11EdgeS005G022082P05AtanDown ^ 2) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3251548347759610441 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P05AtanP0 * (q11EdgeS005G022082P05AtanDown ^ 2)) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3251548347759610441 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (3251548347759610441 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P05AtanP0 * (q11EdgeS005G022082P05AtanDown ^ 2)) = q11EdgeS005G022082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P05AtanDown ^ 2) 0 q11EdgeS005G022082P05AtanP0 q11EdgeS005G022082P05AtanP1 q11EdgeS005G022082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_05ab9672bb6516a0 : q11EdgeS005G022082P05AtanP2 = N3.frac (10572566657818252557171990076076214481) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanP2_exact : (q11EdgeS005G022082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G022082P05AtanP2 = N3.frac (10572566657818252557171990076076214481) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_05ab9672bb6516a0
  have hBridge2 : q11EdgeS005G022082P05AtanP1 = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_eb61b4c92f12155c
  have hBridge3 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1803205021 : Int) * (-1803205021 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P05AtanDown ^ 2) = (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) := pow_two q11EdgeS005G022082P05AtanDown
  have hBridge10 : (q11EdgeS005G022082P05AtanDown ^ 2) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3251548347759610441 : Int) * (3251548347759610441 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (10572566657818252557171990076076214481 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P05AtanP1 * (q11EdgeS005G022082P05AtanDown ^ 2)) = N3.frac (10572566657818252557171990076076214481) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10572566657818252557171990076076214481 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (10572566657818252557171990076076214481 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P05AtanP1 * (q11EdgeS005G022082P05AtanDown ^ 2)) = q11EdgeS005G022082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P05AtanDown ^ 2) 1 q11EdgeS005G022082P05AtanP1 q11EdgeS005G022082P05AtanP2 q11EdgeS005G022082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dccc8a6487f42733 : q11EdgeS005G022082P05AtanP3 = N3.frac (34377211647807285750148326249368812536248889738522996121) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanP3_exact : (q11EdgeS005G022082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G022082P05AtanP3 = N3.frac (34377211647807285750148326249368812536248889738522996121) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_dccc8a6487f42733
  have hBridge2 : q11EdgeS005G022082P05AtanP2 = N3.frac (10572566657818252557171990076076214481) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_05ab9672bb6516a0
  have hBridge3 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1803205021 : Int) * (-1803205021 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P05AtanDown ^ 2) = (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) := pow_two q11EdgeS005G022082P05AtanDown
  have hBridge10 : (q11EdgeS005G022082P05AtanDown ^ 2) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10572566657818252557171990076076214481 : Int) * (3251548347759610441 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (34377211647807285750148326249368812536248889738522996121 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P05AtanP2 * (q11EdgeS005G022082P05AtanDown ^ 2)) = N3.frac (34377211647807285750148326249368812536248889738522996121) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34377211647807285750148326249368812536248889738522996121 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (34377211647807285750148326249368812536248889738522996121 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P05AtanP2 * (q11EdgeS005G022082P05AtanDown ^ 2)) = q11EdgeS005G022082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P05AtanDown ^ 2) 2 q11EdgeS005G022082P05AtanP2 q11EdgeS005G022082P05AtanP3 q11EdgeS005G022082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_93ab020cd1503ade : q11EdgeS005G022082P05AtanP4 = N3.frac (111779165734010215055592674232635058113287874672186057878764789759114099361) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanP4_exact : (q11EdgeS005G022082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G022082P05AtanP4 = N3.frac (111779165734010215055592674232635058113287874672186057878764789759114099361) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_93ab020cd1503ade
  have hBridge2 : q11EdgeS005G022082P05AtanP3 = N3.frac (34377211647807285750148326249368812536248889738522996121) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_dccc8a6487f42733
  have hBridge3 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1803205021 : Int) * (-1803205021 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P05AtanDown ^ 2) = (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) := pow_two q11EdgeS005G022082P05AtanDown
  have hBridge10 : (q11EdgeS005G022082P05AtanDown ^ 2) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34377211647807285750148326249368812536248889738522996121 : Int) * (3251548347759610441 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (111779165734010215055592674232635058113287874672186057878764789759114099361 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P05AtanP3 * (q11EdgeS005G022082P05AtanDown ^ 2)) = N3.frac (111779165734010215055592674232635058113287874672186057878764789759114099361) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111779165734010215055592674232635058113287874672186057878764789759114099361 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (111779165734010215055592674232635058113287874672186057878764789759114099361 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P05AtanP3 * (q11EdgeS005G022082P05AtanDown ^ 2)) = q11EdgeS005G022082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P05AtanDown ^ 2) 3 q11EdgeS005G022082P05AtanP3 q11EdgeS005G022082P05AtanP4 q11EdgeS005G022082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_313d8c5bafc037e3 : q11EdgeS005G022082P05AtanP5 = N3.frac (363455361656368577822950461163317607452731380710984973811835960402390024445846251051927028201) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanP5_exact : (q11EdgeS005G022082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G022082P05AtanP5 = N3.frac (363455361656368577822950461163317607452731380710984973811835960402390024445846251051927028201) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_313d8c5bafc037e3
  have hBridge2 : q11EdgeS005G022082P05AtanP4 = N3.frac (111779165734010215055592674232635058113287874672186057878764789759114099361) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_93ab020cd1503ade
  have hBridge3 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1803205021 : Int) * (-1803205021 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P05AtanDown ^ 2) = (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) := pow_two q11EdgeS005G022082P05AtanDown
  have hBridge10 : (q11EdgeS005G022082P05AtanDown ^ 2) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111779165734010215055592674232635058113287874672186057878764789759114099361 : Int) * (3251548347759610441 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (363455361656368577822950461163317607452731380710984973811835960402390024445846251051927028201 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P05AtanP4 * (q11EdgeS005G022082P05AtanDown ^ 2)) = N3.frac (363455361656368577822950461163317607452731380710984973811835960402390024445846251051927028201) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (363455361656368577822950461163317607452731380710984973811835960402390024445846251051927028201 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (363455361656368577822950461163317607452731380710984973811835960402390024445846251051927028201 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P05AtanP4 * (q11EdgeS005G022082P05AtanDown ^ 2)) = q11EdgeS005G022082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P05AtanDown ^ 2) 4 q11EdgeS005G022082P05AtanP4 q11EdgeS005G022082P05AtanP5 q11EdgeS005G022082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df721b341b56bc5e : q11EdgeS005G022082P05AtanP6 = N3.frac (1181792680678136918794564056517107283274344662406065047096123695583130903737098992547350391091334937538581046641) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanP6_exact : (q11EdgeS005G022082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G022082P05AtanP6 = N3.frac (1181792680678136918794564056517107283274344662406065047096123695583130903737098992547350391091334937538581046641) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_df721b341b56bc5e
  have hBridge2 : q11EdgeS005G022082P05AtanP5 = N3.frac (363455361656368577822950461163317607452731380710984973811835960402390024445846251051927028201) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_313d8c5bafc037e3
  have hBridge3 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1803205021 : Int) * (-1803205021 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3251548347759610441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P05AtanDown ^ 2) = (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanDown) := pow_two q11EdgeS005G022082P05AtanDown
  have hBridge10 : (q11EdgeS005G022082P05AtanDown ^ 2) = N3.frac (3251548347759610441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (363455361656368577822950461163317607452731380710984973811835960402390024445846251051927028201 : Int) * (3251548347759610441 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (1181792680678136918794564056517107283274344662406065047096123695583130903737098992547350391091334937538581046641 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P05AtanP5 * (q11EdgeS005G022082P05AtanDown ^ 2)) = N3.frac (1181792680678136918794564056517107283274344662406065047096123695583130903737098992547350391091334937538581046641) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1181792680678136918794564056517107283274344662406065047096123695583130903737098992547350391091334937538581046641 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (1181792680678136918794564056517107283274344662406065047096123695583130903737098992547350391091334937538581046641 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P05AtanP5 * (q11EdgeS005G022082P05AtanDown ^ 2)) = q11EdgeS005G022082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P05AtanDown ^ 2) 5 q11EdgeS005G022082P05AtanP5 q11EdgeS005G022082P05AtanP6 q11EdgeS005G022082P05AtanP5_exact hBridge19
def q11EdgeS005G022082P05AtanSeries : QI := ⟨((-219731158980172466956781221020483773075964808197740394981123276067782462799310406628296313332782710696665160215355283562688825818534433270069 : Rat) / (45045 * 2 ^ 455)), ((-219731158976360962126238702890118171981439460917954287016219564940176420091490246331257860990776016120193295561485251347368706227047441880779 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS005G022082P05AtanShifted : QI := ⟨((236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987 : Rat) / (4295825958251953125 * 2 ^ 455)), ((236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS005G022082P05AtanPositive : QI := ⟨((236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987 : Rat) / (4295825958251953125 * 2 ^ 455)), ((236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS005G022082P05AtanValue : QI := ⟨((-10154488715 : Rat) / 17179869184), ((-324943638879 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_69a0d0e2db38f2c9 : q11EdgeS005G022082P05AtanSeries.lo = N3.frac (-219731158980172466956781221020483773075964808197740394981123276067782462799310406628296313332782710696665160215355283562688825818534433270069) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fd80ed71cdf8c56 : q11EdgeS005G022082P05AtanSeries.hi = N3.frac (-219731158976360962126238702890118171981439460917954287016219564940176420091490246331257860990776016120193295561485251347368706227047441880779) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanSeries_exact : atser q11EdgeS005G022082P05AtanRatio = q11EdgeS005G022082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082P05AtanRatio q11EdgeS005G022082P05AtanDown q11EdgeS005G022082P05AtanUp q11EdgeS005G022082P05AtanH0 q11EdgeS005G022082P05AtanP6 q11EdgeS005G022082P05AtanSeries
    q11EdgeS005G022082P05AtanDown_exact q11EdgeS005G022082P05AtanUp_exact q11EdgeS005G022082P05AtanH0_exact q11EdgeS005G022082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P05AtanDown = N3.frac (-1803205021) (34359738368) := by simp only [q11EdgeS005G022082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P05AtanUp = N3.frac (-57702560671) (1099511627776) := by simp only [q11EdgeS005G022082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P05AtanH0 = N3.frac (7939688969492722149268018231822432581434283848371060514676827440225214688328530876960961728254241187934758477) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_7a049e6f00230d91
  have hBridge7 : q11EdgeS005G022082P05AtanP6 = N3.frac (1181792680678136918794564056517107283274344662406065047096123695583130903737098992547350391091334937538581046641) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_df721b341b56bc5e
  have hInt8 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-1803205021 : Int) * 1 < (0 : Int) * 34359738368 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-1803205021 : Int) * (7939688969492722149268018231822432581434283848371060514676827440225214688328530876960961728254241187934758477 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (-14316887014967592402518001950341752411276292016921898991160099432564684496796956974889539409376885274628961106148713017 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanH0) = N3.frac (-14316887014967592402518001950341752411276292016921898991160099432564684496796956974889539409376885274628961106148713017) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G022082P05AtanDown) = N3.frac (1803205021) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1803205021) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1803205021 : Int) * (1181792680678136918794564056517107283274344662406065047096123695583130903737098992547350391091334937538581046641 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (2131014495579866176895827174217775625595967615735166433776331717512577168519004567335423805462208828962290724518486384461 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G022082P05AtanDown) * q11EdgeS005G022082P05AtanP6) = N3.frac (2131014495579866176895827174217775625595967615735166433776331717512577168519004567335423805462208828962290724518486384461) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2131014495579866176895827174217775625595967615735166433776331717512577168519004567335423805462208828962290724518486384461 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (2131014495579866176895827174217775625595967615735166433776331717512577168519004567335423805462208828962290724518486384461 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G022082P05AtanDown) * q11EdgeS005G022082P05AtanP6) / (13 : Rat)) = N3.frac (2131014495579866176895827174217775625595967615735166433776331717512577168519004567335423805462208828962290724518486384461) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-14316887014967592402518001950341752411276292016921898991160099432564684496796956974889539409376885274628961106148713017 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (2131014495579866176895827174217775625595967615735166433776331717512577168519004567335423805462208828962290724518486384461 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-219731158980172466956781221020483773075964808197740394981123276067782462799310406628296313332782710696665160215355283562688825818534433270069 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanH0) - (((-q11EdgeS005G022082P05AtanDown) * q11EdgeS005G022082P05AtanP6) / (13 : Rat))) = N3.frac (-219731158980172466956781221020483773075964808197740394981123276067782462799310406628296313332782710696665160215355283562688825818534433270069) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-14316887014967592402518001950341752411276292016921898991160099432564684496796956974889539409376885274628961106148713017 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (2131014495579866176895827174217775625595967615735166433776331717512577168519004567335423805462208828962290724518486384461 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-219731158980172452188850766652011167187882490868555309601067699023079076729331604266136535496081059062178188362248098854014104905423788955339 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanH0) + (((-q11EdgeS005G022082P05AtanDown) * q11EdgeS005G022082P05AtanP6) / (13 : Rat))) = N3.frac (-219731158980172452188850766652011167187882490868555309601067699023079076729331604266136535496081059062178188362248098854014104905423788955339) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-57702560671 : Int) * 34359738368 - (-1803205021 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge44 : (q11EdgeS005G022082P05AtanUp - q11EdgeS005G022082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-219731158980172452188850766652011167187882490868555309601067699023079076729331604266136535496081059062178188362248098854014104905423788955339 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-219731158976360962126238702890118171981439460917954287016219564940176420091490246331257860990776016120193295561485251347368706227047441880779 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanH0) + (((-q11EdgeS005G022082P05AtanDown) * q11EdgeS005G022082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P05AtanUp - q11EdgeS005G022082P05AtanDown)) = N3.frac (-219731158976360962126238702890118171981439460917954287016219564940176420091490246331257860990776016120193295561485251347368706227047441880779) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G022082P05AtanSeries.lo = N3.frac (-219731158980172466956781221020483773075964808197740394981123276067782462799310406628296313332782710696665160215355283562688825818534433270069) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_69a0d0e2db38f2c9
  have hBridge53 : q11EdgeS005G022082P05AtanSeries.hi = N3.frac (-219731158976360962126238702890118171981439460917954287016219564940176420091490246331257860990776016120193295561485251347368706227047441880779) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1fd80ed71cdf8c56
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-219731158980172466956781221020483773075964808197740394981123276067782462799310406628296313332782710696665160215355283562688825818534433270069 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-219731158980172466956781221020483773075964808197740394981123276067782462799310406628296313332782710696665160215355283562688825818534433270069 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanH0) - (((-q11EdgeS005G022082P05AtanDown) * q11EdgeS005G022082P05AtanP6) / (13 : Rat))) = q11EdgeS005G022082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-219731158976360962126238702890118171981439460917954287016219564940176420091490246331257860990776016120193295561485251347368706227047441880779 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-219731158976360962126238702890118171981439460917954287016219564940176420091490246331257860990776016120193295561485251347368706227047441880779 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G022082P05AtanDown * q11EdgeS005G022082P05AtanH0) + (((-q11EdgeS005G022082P05AtanDown) * q11EdgeS005G022082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P05AtanUp - q11EdgeS005G022082P05AtanDown)) = q11EdgeS005G022082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0285389b71b6f6b9 : q11EdgeS005G022082P05AtanShifted.lo = N3.frac (236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dce47e20d8126039 : q11EdgeS005G022082P05AtanShifted.hi = N3.frac (236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanShifted_exact : atanS q11EdgeS005G022082P05AtanReduced = q11EdgeS005G022082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082P05AtanReduced q11EdgeS005G022082P05AtanRatio q11EdgeS005G022082P05AtanIndex q11EdgeS005G022082P05AtanSeries q11EdgeS005G022082P05AtanShifted
    q11EdgeS005G022082P05AtanIndex_exact q11EdgeS005G022082P05AtanRatio_exact q11EdgeS005G022082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P05AtanSeries.lo = N3.frac (-219731158980172466956781221020483773075964808197740394981123276067782462799310406628296313332782710696665160215355283562688825818534433270069) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_69a0d0e2db38f2c9
  have hBridge9 : q11EdgeS005G022082P05AtanSeries.hi = N3.frac (-219731158976360962126238702890118171981439460917954287016219564940176420091490246331257860990776016120193295561485251347368706227047441880779) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1fd80ed71cdf8c56
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-219731158980172466956781221020483773075964808197740394981123276067782462799310406628296313332782710696665160215355283562688825818534433270069 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G022082P05AtanSeries.lo) = N3.frac (236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-219731158976360962126238702890118171981439460917954287016219564940176420091490246331257860990776016120193295561485251347368706227047441880779 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G022082P05AtanSeries.hi) = N3.frac (236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082P05AtanShifted.lo = N3.frac (236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0285389b71b6f6b9
  have hBridge21 : q11EdgeS005G022082P05AtanShifted.hi = N3.frac (236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dce47e20d8126039
  have hInt22 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G022082P05AtanSeries.lo) = q11EdgeS005G022082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G022082P05AtanSeries.hi) = q11EdgeS005G022082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0738f330d71809cf : q11EdgeS005G022082P05AtanPositive.lo = N3.frac (236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76e35b3f6653b2a8 : q11EdgeS005G022082P05AtanPositive.hi = N3.frac (236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G022082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P05AtanPositive_exact : atanP q11EdgeS005G022082P05AtanMagnitude = q11EdgeS005G022082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082P05AtanMagnitude q11EdgeS005G022082P05AtanReduced q11EdgeS005G022082P05AtanShifted q11EdgeS005G022082P05AtanPositive
    q11EdgeS005G022082P05AtanReduced_exact q11EdgeS005G022082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P05AtanMagnitude = N3.frac (524262259868427839947) (781192547643750000000) := by simp only [q11EdgeS005G022082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (781192547643750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (524262259868427839947 : Int) * 1 ≤ (1 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P05AtanShifted.lo = N3.frac (236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0285389b71b6f6b9
  have hBridge10 : q11EdgeS005G022082P05AtanShifted.hi = N3.frac (236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dce47e20d8126039
  have hBridge11 : q11EdgeS005G022082P05AtanPositive.lo = N3.frac (236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0738f330d71809cf
  have hBridge12 : q11EdgeS005G022082P05AtanPositive.hi = N3.frac (236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_76e35b3f6653b2a8
  have hInt13 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G022082P05AtanShifted.lo = q11EdgeS005G022082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G022082P05AtanShifted.hi = q11EdgeS005G022082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G022082P05AtanValue_exact : atanI q11EdgeS005G022082P05AtanArgument = q11EdgeS005G022082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082P05AtanArgument q11EdgeS005G022082P05AtanMagnitude q11EdgeS005G022082P05AtanPositive q11EdgeS005G022082P05AtanValue
    q11EdgeS005G022082P05AtanMagnitude_exact q11EdgeS005G022082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P05AtanArgument = N3.frac (-524262259868427839947) (781192547643750000000) := by simp only [q11EdgeS005G022082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (781192547643750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-524262259868427839947 : Int) * 1 < (0 : Int) * 781192547643750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P05AtanPositive.lo = N3.frac (236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0738f330d71809cf
  have hBridge10 : q11EdgeS005G022082P05AtanPositive.hi = N3.frac (236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_76e35b3f6653b2a8
  have hBridge11 : (-q11EdgeS005G022082P05AtanPositive.hi) = N3.frac (-236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-649887277760 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) ≤ (-236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 361792647476732847317975765370655111092070568106894163850077522221363189627499613318438217138804485462302341931469982260311471359281392722029401714859180032 rfl
  have hInt14 : (-236228838061980795821623961759262913723427982997607026256908360260948076956169305495379343807543241079797913907560857029003948807961960431929809753708441893 : Int) * 1099511627776 < ((-649887277760 : Int)+1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37871052912617889801095168788465546256071217686077540561296086446750784164834486489035853654670609882968016781350574197404179646101263277970598285140819967 rfl
  have hBridge15 : (rdn (-q11EdgeS005G022082P05AtanPositive.hi)) = N3.frac (-649887277760) 1099511627776 := root129_rdn_cert (-649887277760 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G022082P05AtanPositive.lo) = N3.frac (-236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-649887277758 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (-236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 361794196445912145083603478486410656218932252612252349798841127050430972592669952480466393436933049035721135242595410730038922806530884673509216751177433087 rfl
  have hInt19 : (-236228838061617302394849622486443371841887778327811565652345737967532763837514218479477185535387536601832646347895804459510870413256804423460032029949152987 : Int) * 1099511627776 ≤ (-649887277758 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37869503943438592035467455672710001129209533180719354612532481617683001199664147327007677356542046309549223470225145727676728198851771326490783248822566912 rfl
  have hBridge20 : (rup (-q11EdgeS005G022082P05AtanPositive.lo)) = N3.frac (-649887277758) 1099511627776 := root129_rup_cert (-649887277758 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G022082P05AtanValue.lo = N3.frac (-10154488715) (17179869184) := by simp only [q11EdgeS005G022082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G022082P05AtanValue.hi = N3.frac (-324943638879) (549755813888) := by simp only [q11EdgeS005G022082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-649887277760 : Int) * 17179869184 = (-10154488715 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G022082P05AtanPositive.hi)) = q11EdgeS005G022082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-649887277758 : Int) * 549755813888 = (-324943638879 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G022082P05AtanPositive.lo)) = q11EdgeS005G022082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G022082P05 : EV := ⟨⟨((48658299591 : Rat) / 1099511627776), ((48658299595 : Rat) / 1099511627776)⟩, ⟨((47501034337 : Rat) / 1099511627776), ((23750517169 : Rat) / 549755813888)⟩, ⟨((-10154488715 : Rat) / 17179869184), ((-324943638879 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G022082P05AtU_exact : edge q11EdgeS005G022082P05U q11EdgeS005G022082Y = q11EdgeS005G022082P05 := by
  refine q11Edge082_exact q11EdgeS005G022082P05U q11EdgeS005G022082Y q11EdgeS005G022082P05LogArgument q11EdgeS005G022082P05AtanArgument q11EdgeS005G022082P05LogValue q11EdgeS005G022082P05AtanValue q11EdgeS005G022082P05
    q11EdgeS005G022082P05LogArgument_exact q11EdgeS005G022082P05AtanArgument_exact q11EdgeS005G022082P05LogValue_exact q11EdgeS005G022082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P05U = N3.frac (-524262259868427839947) (901025175447159422500) := by simp only [q11EdgeS005G022082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (901025175447159422500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-524262259868427839947 : Int) * 1 < (0 : Int) * 901025175447159422500 := by decide +kernel
  have hBridge19 : q11EdgeS005G022082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082P05LogValue.lo = N3.frac (47501034337) (549755813888) := by simp only [q11EdgeS005G022082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082P05LogValue.hi = N3.frac (23750517169) (274877906944) := by simp only [q11EdgeS005G022082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (47501034337 : Int) * (1099511627776 : Int) = (47501034337 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.lo) = N3.frac (47501034337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (23750517169 : Int) * (549755813888 : Int) = (23750517169 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.hi) = N3.frac (23750517169) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082P05AtanValue.lo = N3.frac (-10154488715) (17179869184) := by simp only [q11EdgeS005G022082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082P05AtanValue.hi = N3.frac (-324943638879) (549755813888) := by simp only [q11EdgeS005G022082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((23750517169 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-526005296719 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.hi) - (1 : Rat)) = N3.frac (-526005296719) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (495343828661531122654175559680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-524262259868427839947 : Int) * (-526005296719 : Int) * (495343828661531122654175559680000 : Int) = (275764725560665871851361976233893 : Int) * 901025175447159422500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.hi) - (1 : Rat))) = N3.frac (275764725560665871851361976233893) (495343828661531122654175559680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (193493683070910594786787328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (-10154488715 : Int) * (193493683070910594786787328 : Int) = (-99157636366131990191015625 : Int) * 360410070178863769 * 17179869184 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082P05AtanValue.lo) = N3.frac (-99157636366131990191015625) (193493683070910594786787328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (495343828661531122654175559680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (193493683070910594786787328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (495343828661531122654175559680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((275764725560665871851361976233893 : Int) * 193493683070910594786787328 + (-99157636366131990191015625 : Int) * 495343828661531122654175559680000) * (495343828661531122654175559680000 : Int) = (21921176463367976962361976233893 : Int) * 495343828661531122654175559680000 * 193493683070910594786787328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P05AtanValue.lo)) = N3.frac (21921176463367976962361976233893) (495343828661531122654175559680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((47501034337 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1052010593439 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1052010593439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (901025175447159422500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-524262259868427839947 : Int) * (-1052010593439 : Int) * (990687657323062245308351119360000 : Int) = (551529451121856005962592380307733 : Int) * 901025175447159422500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.lo) - (1 : Rat))) = N3.frac (551529451121856005962592380307733) (990687657323062245308351119360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (-324943638879 : Int) * (6191797858269139033177194496 : Int) = (-3173044363706458779266953125 : Int) * 360410070178863769 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082P05AtanValue.hi) = N3.frac (-3173044363706458779266953125) (6191797858269139033177194496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((551529451121856005962592380307733 : Int) * 6191797858269139033177194496 + (-3173044363706458779266953125 : Int) * 990687657323062245308351119360000) * (990687657323062245308351119360000 : Int) = (43842352928822601279879880307733 : Int) * 990687657323062245308351119360000 * 6191797858269139033177194496 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P05AtanValue.hi)) = N3.frac (43842352928822601279879880307733) (990687657323062245308351119360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (495343828661531122654175559680000 : Nat) := by decide +kernel
  have hInt79 : (48658299591 : Int) * 495343828661531122654175559680000 ≤ (21921176463367976962361976233893 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (21921176463367976962361976233893 : Int) * 1099511627776 < ((48658299591 : Int)+1) * 495343828661531122654175559680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P05AtanValue.lo))) = N3.frac (48658299591) 1099511627776 := root129_rdn_cert (48658299591 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (990687657323062245308351119360000 : Nat) := by decide +kernel
  have hInt83 : ((48658299595 : Int)-1) * 990687657323062245308351119360000 < (43842352928822601279879880307733 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (43842352928822601279879880307733 : Int) * 1099511627776 ≤ (48658299595 : Int) * 990687657323062245308351119360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P05AtanValue.hi))) = N3.frac (48658299595) 1099511627776 := root129_rup_cert (48658299595 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082P05.g.lo = N3.frac (48658299591) (1099511627776) := by simp only [q11EdgeS005G022082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (48658299591 : Int) * 1099511627776 = (48658299591 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P05AtanValue.lo))) = q11EdgeS005G022082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082P05.g.hi = N3.frac (48658299595) (1099511627776) := by simp only [q11EdgeS005G022082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (48658299595 : Int) * 1099511627776 = (48658299595 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P05AtanValue.hi))) = q11EdgeS005G022082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082P05.l.lo = N3.frac (47501034337) (1099511627776) := by simp only [q11EdgeS005G022082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (47501034337 : Int) * 1099511627776 = (47501034337 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.lo) = q11EdgeS005G022082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082P05.l.hi = N3.frac (23750517169) (549755813888) := by simp only [q11EdgeS005G022082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (23750517169 : Int) * 549755813888 = (23750517169 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P05LogValue.hi) = q11EdgeS005G022082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082P05.a.lo = N3.frac (-10154488715) (17179869184) := by simp only [q11EdgeS005G022082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-10154488715 : Int) * 17179869184 = (-10154488715 : Int) * 17179869184 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082P05AtanValue.lo = q11EdgeS005G022082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082P05.a.hi = N3.frac (-324943638879) (549755813888) := by simp only [q11EdgeS005G022082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-324943638879 : Int) * 549755813888 = (-324943638879 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082P05AtanValue.hi = q11EdgeS005G022082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082P05_exact : edge (q11EdgeS005G022082X - pinnedEdge 5) q11EdgeS005G022082Y = q11EdgeS005G022082P05 := by
  rw [q11EdgeS005G022082P05U_exact]
  exact q11EdgeS005G022082P05AtU_exact

end Li2Lean.P0.Q11Data
end
