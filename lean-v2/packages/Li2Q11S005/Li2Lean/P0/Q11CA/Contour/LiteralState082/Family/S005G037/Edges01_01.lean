/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G037.Coordinates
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

def q11EdgeS005G037082P01U : Rat := ((-214243135884101946113 : Rat) / 415532793952974002500)
def q11EdgeS005G037082P01LogArgument : Rat := ((49292155052389381856508885255793955808769 : Rat) / 172667502850364747738587414440870006250000)
def q11EdgeS005G037082P01AtanArgument : Rat := ((-214243135884101946113 : Rat) / 58241169106875000000)
theorem q11EdgeS005G037082P01U_exact : q11EdgeS005G037082X - pinnedEdge 1 = q11EdgeS005G037082P01U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 32 - (12 : Int) * 831065587905948005000) * (415532793952974002500 : Int) = (-214243135884101946113 : Int) * 831065587905948005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X - pinnedEdge 1) = N3.frac (-214243135884101946113) (415532793952974002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082P01U = N3.frac (-214243135884101946113) (415532793952974002500) := by simp only [q11EdgeS005G037082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-214243135884101946113 : Int) * 415532793952974002500 = (-214243135884101946113 : Int) * 415532793952974002500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X - pinnedEdge 1) = q11EdgeS005G037082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082P01LogArgument_exact : q11EdgeS005G037082P01U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082P01LogArgument := by
  have hBridge1 : q11EdgeS005G037082P01U = N3.frac (-214243135884101946113) (415532793952974002500) := by simp only [q11EdgeS005G037082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-214243135884101946113 : Int) * (-214243135884101946113 : Int) * (172667502850364747738587414440870006250000 : Int) = (45900121273453770971336619630793955808769 : Int) * 415532793952974002500 * 415532793952974002500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P01U * q11EdgeS005G037082P01U) = N3.frac (45900121273453770971336619630793955808769) (172667502850364747738587414440870006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01U ^ 2) = (q11EdgeS005G037082P01U * q11EdgeS005G037082P01U) := pow_two q11EdgeS005G037082P01U
  have hBridge8 : (q11EdgeS005G037082P01U ^ 2) = N3.frac (45900121273453770971336619630793955808769) (172667502850364747738587414440870006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23296467642750000 : Int) * (23296467642750000 : Int) * (27626800456058359638173986310539201 : Int) = (542725404629697741627562500000000 : Int) * 166213117581189601 * 166213117581189601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G037082Y * q11EdgeS005G037082Y) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G037082Y ^ 2) = (q11EdgeS005G037082Y * q11EdgeS005G037082Y) := pow_two q11EdgeS005G037082Y
  have hBridge16 : (q11EdgeS005G037082Y ^ 2) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := hBridge15.trans hBridge14
  have hInt17 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((45900121273453770971336619630793955808769 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 172667502850364747738587414440870006250000) * (172667502850364747738587414440870006250000 : Int) = (49292155052389381856508885255793955808769 : Int) * 172667502850364747738587414440870006250000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082P01U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (49292155052389381856508885255793955808769) (172667502850364747738587414440870006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082P01LogArgument = N3.frac (49292155052389381856508885255793955808769) (172667502850364747738587414440870006250000) := by simp only [q11EdgeS005G037082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49292155052389381856508885255793955808769 : Int) * 172667502850364747738587414440870006250000 = (49292155052389381856508885255793955808769 : Int) * 172667502850364747738587414440870006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082P01U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082P01AtanArgument_exact : q11EdgeS005G037082P01U / q11EdgeS005G037082Y = q11EdgeS005G037082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G037082P01U = N3.frac (-214243135884101946113) (415532793952974002500) := by simp only [q11EdgeS005G037082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58241169106875000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-214243135884101946113 : Int) * 166213117581189601 * (58241169106875000000 : Int) = (-214243135884101946113 : Int) * 415532793952974002500 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P01U / q11EdgeS005G037082Y) = N3.frac (-214243135884101946113) (58241169106875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082P01AtanArgument = N3.frac (-214243135884101946113) (58241169106875000000) := by simp only [q11EdgeS005G037082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (58241169106875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (58241169106875000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-214243135884101946113 : Int) * 58241169106875000000 = (-214243135884101946113 : Int) * 58241169106875000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P01U / q11EdgeS005G037082Y) = q11EdgeS005G037082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082P01LogK : Int := -2
def q11EdgeS005G037082P01LogDown : Rat := ((627764886195 : Rat) / 549755813888)
def q11EdgeS005G037082P01LogUp : Rat := ((1255529772391 : Rat) / 1099511627776)
def q11EdgeS005G037082P01LogY : Rat := ((78009072307 : Rat) / 1177520700083)
theorem q11EdgeS005G037082P01LogK_exact : logRed q11EdgeS005G037082P01LogArgument = q11EdgeS005G037082P01LogK := by
  have hBridge1 : q11EdgeS005G037082P01LogArgument = N3.frac (49292155052389381856508885255793955808769) (172667502850364747738587414440870006250000) := by simp only [q11EdgeS005G037082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (172667502850364747738587414440870006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (12330527038423356977426916656683328035329 : Int) * 49292155052389381856508885255793955808769 + (-3520050041972097860608540545173862010880 : Int) * 172667502850364747738587414440870006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082P01LogArgument.num = (49292155052389381856508885255793955808769 : Int) ∧ q11EdgeS005G037082P01LogArgument.den = (172667502850364747738587414440870006250000 : Nat) := N3.canonical hInt2 (12330527038423356977426916656683328035329) (-3520050041972097860608540545173862010880) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 49292155052389381856508885255793955808769 := by decide +kernel
  have hInt6 : (49292155052389381856508885255793955808769 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 49292155052389381856508885255793955808769 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 172667502850364747738587414440870006250000 := by decide +kernel
  have hInt9 : (172667502850364747738587414440870006250000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 172667502850364747738587414440870006250000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (86333751425182373869293707220435003125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (49292155052389381856508885255793955808769 : Int) * 2 * (86333751425182373869293707220435003125000 : Int) = (49292155052389381856508885255793955808769 : Int) * 172667502850364747738587414440870006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G037082P01LogArgument / pow2z (-1 : Int)) = N3.frac (49292155052389381856508885255793955808769) (86333751425182373869293707220435003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (86333751425182373869293707220435003125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (49292155052389381856508885255793955808769 : Int) * 3 ≤ (4 : Int) * 86333751425182373869293707220435003125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082P01LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (86333751425182373869293707220435003125000 : Int) := by decide +kernel
  have hInt45 : 0 < (3 : Int) := by decide +kernel
  have hInt46 : (49292155052389381856508885255793955808769 : Int) * 3 < (2 : Int) * 86333751425182373869293707220435003125000 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082P01LogArgument / pow2z (-1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge39] using N3.lt hInt44 hInt45 hInt46
  have hInt48 : (135 : Int) - 136 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082P01LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49292155052389381856508885255793955808769 : Int) - (Nat.log2 172667502850364747738587414440870006250000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_lower q11EdgeS005G037082P01LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G037082P01LogDown_exact : rdn (q11EdgeS005G037082P01LogArgument / pow2z q11EdgeS005G037082P01LogK) = q11EdgeS005G037082P01LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G037082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G037082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G037082P01LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G037082P01LogArgument = N3.frac (49292155052389381856508885255793955808769) (172667502850364747738587414440870006250000) := by simp only [q11EdgeS005G037082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (43166875712591186934646853610217501562500 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (49292155052389381856508885255793955808769 : Int) * 4 * (43166875712591186934646853610217501562500 : Int) = (49292155052389381856508885255793955808769 : Int) * 172667502850364747738587414440870006250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082P01LogArgument / pow2z q11EdgeS005G037082P01LogK) = N3.frac (49292155052389381856508885255793955808769) (43166875712591186934646853610217501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (43166875712591186934646853610217501562500 : Nat) := by decide +kernel
  have hInt18 : (1255529772390 : Int) * 43166875712591186934646853610217501562500 ≤ (49292155052389381856508885255793955808769 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (49292155052389381856508885255793955808769 : Int) * 1099511627776 < ((1255529772390 : Int)+1) * 43166875712591186934646853610217501562500 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G037082P01LogArgument / pow2z q11EdgeS005G037082P01LogK)) = N3.frac (1255529772390) 1099511627776 := root129_rdn_cert (1255529772390 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082P01LogDown = N3.frac (627764886195) (549755813888) := by simp only [q11EdgeS005G037082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1255529772390 : Int) * 549755813888 = (627764886195 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G037082P01LogArgument / pow2z q11EdgeS005G037082P01LogK)) = q11EdgeS005G037082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G037082P01LogUp_exact : rup (q11EdgeS005G037082P01LogArgument / pow2z q11EdgeS005G037082P01LogK) = q11EdgeS005G037082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G037082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G037082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G037082P01LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G037082P01LogArgument = N3.frac (49292155052389381856508885255793955808769) (172667502850364747738587414440870006250000) := by simp only [q11EdgeS005G037082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (172667502850364747738587414440870006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43166875712591186934646853610217501562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (49292155052389381856508885255793955808769 : Int) * 4 * (43166875712591186934646853610217501562500 : Int) = (49292155052389381856508885255793955808769 : Int) * 172667502850364747738587414440870006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G037082P01LogArgument / pow2z q11EdgeS005G037082P01LogK) = N3.frac (49292155052389381856508885255793955808769) (43166875712591186934646853610217501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (43166875712591186934646853610217501562500 : Nat) := by decide +kernel
  have hInt25 : ((1255529772391 : Int)-1) * 43166875712591186934646853610217501562500 < (49292155052389381856508885255793955808769 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (49292155052389381856508885255793955808769 : Int) * 1099511627776 ≤ (1255529772391 : Int) * 43166875712591186934646853610217501562500 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G037082P01LogArgument / pow2z q11EdgeS005G037082P01LogK)) = N3.frac (1255529772391) 1099511627776 := root129_rup_cert (1255529772391 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G037082P01LogUp = N3.frac (1255529772391) (1099511627776) := by simp only [q11EdgeS005G037082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1255529772391 : Int) * 1099511627776 = (1255529772391 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G037082P01LogArgument / pow2z q11EdgeS005G037082P01LogK)) = q11EdgeS005G037082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G037082P01LogY_exact : logCoordinate q11EdgeS005G037082P01LogDown = q11EdgeS005G037082P01LogY := by
  have hBridge1 : q11EdgeS005G037082P01LogDown = N3.frac (627764886195) (549755813888) := by simp only [q11EdgeS005G037082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((627764886195 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (78009072307 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082P01LogDown - (1 : Rat)) = N3.frac (78009072307) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((627764886195 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1177520700083 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P01LogDown + (1 : Rat)) = N3.frac (1177520700083) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78009072307 : Int) * 549755813888 * (1177520700083 : Int) = (78009072307 : Int) * 549755813888 * (1177520700083 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082P01LogDown - (1 : Rat)) / (q11EdgeS005G037082P01LogDown + (1 : Rat))) = N3.frac (78009072307) (1177520700083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082P01LogDown = ((q11EdgeS005G037082P01LogDown - (1 : Rat)) / (q11EdgeS005G037082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082P01LogDown = N3.frac (78009072307) (1177520700083) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (78009072307 : Int) * 1177520700083 = (78009072307 : Int) * 1177520700083 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082P01LogDown = q11EdgeS005G037082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082P01LogH0 : Rat := ((2540547212653832741788420672403587539057851289377902236199065373374923407783225173956064506752610115805401294267811969447636 : Rat) / 2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255)
def q11EdgeS005G037082P01LogH1 : Rat := ((611474106819350737835988441566378205978772525796735261467634976381210119643654922696518271255664869 : Rat) / 1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295)
def q11EdgeS005G037082P01LogH2 : Rat := ((264734469386787788904235192751982353598028752491319306803917315760607092896 : Rat) / 1319521594161990178233741710899985474949722009124533868380933903301481817655)
def q11EdgeS005G037082P01LogH3 : Rat := ((27283283226530886319575291906221896911172339302377 : Rat) / 190330941793968397599916342852024857607627094773779)
def q11EdgeS005G037082P01LogH4 : Rat := ((15306873728623331586996020 : Rat) / 137268944913271885184482011)
def q11EdgeS005G037082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P01LogP1 : Rat := ((6085415362198754302249 : Rat) / 1386554999123958436206889)
def q11EdgeS005G037082P01LogP2 : Rat := ((37032280130484596012378814770938486846458001 : Rat) / 1922534765595640379797134776283079369774011058321)
def q11EdgeS005G037082P01LogP3 : Rat := ((225356806403298650076117954125104578108937948289278986385838344249 : Rat) / 2665700190226242784310589314949465605959034361867745188648351319800973369)
def q11EdgeS005G037082P01LogP4 : Rat := ((1371389771662684207460821265844765104191416451700537445478842807487924223544119456916001 : Rat) / 3696139924923883900550377971634310101443743971991551237497211968102117827768154877301194463339041)
def q11EdgeS005G037082P01LogP5 : Rat := ((8345476384038340375415108976552326563025453487550850356565907196144666981341521239423626189533806596158386249 : Rat) / 5124901290364863641899158188194414679946628913928419981446490746169999010479937259214739716279023291433292681425626853449)
def q11EdgeS005G037082P01LogP6 : Rat := ((50785690192293827453180999194995220561842710017830132846354322087410973363181281987576817995448406772825368221410530920809831374001 : Rat) / 7105957504172226966296919709198128451093031619864370395808542661334245123931199487415561725400090886572975594435711369219460786191605759847210161)
theorem q11EdgeS005G037082P01LogH6_exact : hsum (q11EdgeS005G037082P01LogY ^ 2) 6 0 = q11EdgeS005G037082P01LogH6 := by
  have hBridge1 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge8 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082P01LogH5_exact : hsum (q11EdgeS005G037082P01LogY ^ 2) 5 1 = q11EdgeS005G037082P01LogH5 := by
  have hBridge1 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge8 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6085415362198754302249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1386554999123958436206889 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH6)) = q11EdgeS005G037082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P01LogY ^ 2) 5 0 q11EdgeS005G037082P01LogH6 q11EdgeS005G037082P01LogH5 q11EdgeS005G037082P01LogH6_exact hBridge32
theorem q11EdgeS005G037082P01LogH4_exact : hsum (q11EdgeS005G037082P01LogY ^ 2) 4 2 = q11EdgeS005G037082P01LogH4 := by
  have hBridge1 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge8 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P01LogH4 = N3.frac (15306873728623331586996020) (137268944913271885184482011) := by simp only [q11EdgeS005G037082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15252104990363542798275779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6085415362198754302249 : Int) * (1 : Int) * (15252104990363542798275779 : Int) = (6085415362198754302249 : Int) * 1386554999123958436206889 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH5) = N3.frac (6085415362198754302249) (15252104990363542798275779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15252104990363542798275779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137268944913271885184482011 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15252104990363542798275779 + (6085415362198754302249 : Int) * 9) * (137268944913271885184482011 : Int) = (15306873728623331586996020 : Int) * 9 * 15252104990363542798275779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH5)) = N3.frac (15306873728623331586996020) (137268944913271885184482011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137268944913271885184482011 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (137268944913271885184482011 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15306873728623331586996020 : Int) * 137268944913271885184482011 = (15306873728623331586996020 : Int) * 137268944913271885184482011 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH5)) = q11EdgeS005G037082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P01LogY ^ 2) 4 1 q11EdgeS005G037082P01LogH5 q11EdgeS005G037082P01LogH4 q11EdgeS005G037082P01LogH5_exact hBridge32
theorem q11EdgeS005G037082P01LogH3_exact : hsum (q11EdgeS005G037082P01LogY ^ 2) 3 3 = q11EdgeS005G037082P01LogH3 := by
  have hBridge1 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge8 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P01LogH3 = N3.frac (27283283226530886319575291906221896911172339302377) (190330941793968397599916342852024857607627094773779) := by simp only [q11EdgeS005G037082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P01LogH4 = N3.frac (15306873728623331586996020) (137268944913271885184482011) := by simp only [q11EdgeS005G037082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (137268944913271885184482011 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (190330941793968397599916342852024857607627094773779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6085415362198754302249 : Int) * (15306873728623331586996020 : Int) * (190330941793968397599916342852024857607627094773779 : Int) = (93148684535400948158671498789774395797040048980 : Int) * 1386554999123958436206889 * 137268944913271885184482011 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH4) = N3.frac (93148684535400948158671498789774395797040048980) (190330941793968397599916342852024857607627094773779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (190330941793968397599916342852024857607627094773779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (190330941793968397599916342852024857607627094773779 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 190330941793968397599916342852024857607627094773779 + (93148684535400948158671498789774395797040048980 : Int) * 7) * (190330941793968397599916342852024857607627094773779 : Int) = (27283283226530886319575291906221896911172339302377 : Int) * 7 * 190330941793968397599916342852024857607627094773779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH4)) = N3.frac (27283283226530886319575291906221896911172339302377) (190330941793968397599916342852024857607627094773779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (190330941793968397599916342852024857607627094773779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (190330941793968397599916342852024857607627094773779 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27283283226530886319575291906221896911172339302377 : Int) * 190330941793968397599916342852024857607627094773779 = (27283283226530886319575291906221896911172339302377 : Int) * 190330941793968397599916342852024857607627094773779 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH4)) = q11EdgeS005G037082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P01LogY ^ 2) 3 2 q11EdgeS005G037082P01LogH4 q11EdgeS005G037082P01LogH3 q11EdgeS005G037082P01LogH4_exact hBridge32
theorem q11EdgeS005G037082P01LogH2_exact : hsum (q11EdgeS005G037082P01LogY ^ 2) 2 4 = q11EdgeS005G037082P01LogH2 := by
  have hBridge1 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge8 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P01LogH2 = N3.frac (264734469386787788904235192751982353598028752491319306803917315760607092896) (1319521594161990178233741710899985474949722009124533868380933903301481817655) := by simp only [q11EdgeS005G037082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P01LogH3 = N3.frac (27283283226530886319575291906221896911172339302377) (190330941793968397599916342852024857607627094773779) := by simp only [q11EdgeS005G037082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (190330941793968397599916342852024857607627094773779 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (263904318832398035646748342179997094989944401824906773676186780660296363531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6085415362198754302249 : Int) * (27283283226530886319575291906221896911172339302377 : Int) * (263904318832398035646748342179997094989944401824906773676186780660296363531 : Int) = (166030110877950651497370114397051721616870133282506625546107020062145873 : Int) * 1386554999123958436206889 * 190330941793968397599916342852024857607627094773779 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH3) = N3.frac (166030110877950651497370114397051721616870133282506625546107020062145873) (263904318832398035646748342179997094989944401824906773676186780660296363531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (263904318832398035646748342179997094989944401824906773676186780660296363531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1319521594161990178233741710899985474949722009124533868380933903301481817655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 263904318832398035646748342179997094989944401824906773676186780660296363531 + (166030110877950651497370114397051721616870133282506625546107020062145873 : Int) * 5) * (1319521594161990178233741710899985474949722009124533868380933903301481817655 : Int) = (264734469386787788904235192751982353598028752491319306803917315760607092896 : Int) * 5 * 263904318832398035646748342179997094989944401824906773676186780660296363531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH3)) = N3.frac (264734469386787788904235192751982353598028752491319306803917315760607092896) (1319521594161990178233741710899985474949722009124533868380933903301481817655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1319521594161990178233741710899985474949722009124533868380933903301481817655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1319521594161990178233741710899985474949722009124533868380933903301481817655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (264734469386787788904235192751982353598028752491319306803917315760607092896 : Int) * 1319521594161990178233741710899985474949722009124533868380933903301481817655 = (264734469386787788904235192751982353598028752491319306803917315760607092896 : Int) * 1319521594161990178233741710899985474949722009124533868380933903301481817655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH3)) = q11EdgeS005G037082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P01LogY ^ 2) 2 3 q11EdgeS005G037082P01LogH3 q11EdgeS005G037082P01LogH2 q11EdgeS005G037082P01LogH3_exact hBridge32
theorem q11EdgeS005G037082P01LogH1_exact : hsum (q11EdgeS005G037082P01LogY ^ 2) 1 5 = q11EdgeS005G037082P01LogH1 := by
  have hBridge1 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge8 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P01LogH1 = N3.frac (611474106819350737835988441566378205978772525796735261467634976381210119643654922696518271255664869) (1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295) := by simp only [q11EdgeS005G037082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P01LogH2 = N3.frac (264734469386787788904235192751982353598028752491319306803917315760607092896) (1319521594161990178233741710899985474949722009124533868380933903301481817655) := by simp only [q11EdgeS005G037082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1319521594161990178233741710899985474949722009124533868380933903301481817655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6085415362198754302249 : Int) * (264734469386787788904235192751982353598028752491319306803917315760607092896 : Int) * (1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295 : Int) = (1611019206909894245176076246717039240554770418129307280595001644360678061909367941821184804723104 : Int) * 1386554999123958436206889 * 1319521594161990178233741710899985474949722009124533868380933903301481817655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH2) = N3.frac (1611019206909894245176076246717039240554770418129307280595001644360678061909367941821184804723104) (1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295 + (1611019206909894245176076246717039240554770418129307280595001644360678061909367941821184804723104 : Int) * 3) * (1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295 : Int) = (611474106819350737835988441566378205978772525796735261467634976381210119643654922696518271255664869 : Int) * 3 * 1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH2)) = N3.frac (611474106819350737835988441566378205978772525796735261467634976381210119643654922696518271255664869) (1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (611474106819350737835988441566378205978772525796735261467634976381210119643654922696518271255664869 : Int) * 1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295 = (611474106819350737835988441566378205978772525796735261467634976381210119643654922696518271255664869 : Int) * 1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH2)) = q11EdgeS005G037082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P01LogY ^ 2) 1 4 q11EdgeS005G037082P01LogH2 q11EdgeS005G037082P01LogH1 q11EdgeS005G037082P01LogH2_exact hBridge32
theorem q11EdgeS005G037082P01LogH0_exact : hsum (q11EdgeS005G037082P01LogY ^ 2) 0 6 = q11EdgeS005G037082P01LogH0 := by
  have hBridge1 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge8 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P01LogH0 = N3.frac (2540547212653832741788420672403587539057851289377902236199065373374923407783225173956064506752610115805401294267811969447636) (2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255) := by simp only [q11EdgeS005G037082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P01LogH1 = N3.frac (611474106819350737835988441566378205978772525796735261467634976381210119643654922696518271255664869) (1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295) := by simp only [q11EdgeS005G037082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6085415362198754302249 : Int) * (611474106819350737835988441566378205978772525796735261467634976381210119643654922696518271255664869 : Int) * (2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255 : Int) = (3721073923225239048337369247352272484269976983334345383052454020773897595656230644768347194493586545921416962126676990381 : Int) * 1386554999123958436206889 * 1829589262837322530772437095958983500214653266135817862561119924210548324745236664264091259352825295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH1) = N3.frac (3721073923225239048337369247352272484269976983334345383052454020773897595656230644768347194493586545921416962126676990381) (2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255 + (3721073923225239048337369247352272484269976983334345383052454020773897595656230644768347194493586545921416962126676990381 : Int) * 1) * (2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255 : Int) = (2540547212653832741788420672403587539057851289377902236199065373374923407783225173956064506752610115805401294267811969447636 : Int) * 1 * 2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH1)) = N3.frac (2540547212653832741788420672403587539057851289377902236199065373374923407783225173956064506752610115805401294267811969447636) (2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2540547212653832741788420672403587539057851289377902236199065373374923407783225173956064506752610115805401294267811969447636 : Int) * 2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255 = (2540547212653832741788420672403587539057851289377902236199065373374923407783225173956064506752610115805401294267811969447636 : Int) * 2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P01LogY ^ 2) * q11EdgeS005G037082P01LogH1)) = q11EdgeS005G037082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P01LogY ^ 2) 0 5 q11EdgeS005G037082P01LogH1 q11EdgeS005G037082P01LogH0 q11EdgeS005G037082P01LogH1_exact hBridge32
theorem q11EdgeS005G037082P01LogP0_exact : (q11EdgeS005G037082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P01LogP0 := by
  have hBridge1 : q11EdgeS005G037082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082P01LogP1_exact : (q11EdgeS005G037082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P01LogP1 := by
  have hBridge1 : q11EdgeS005G037082P01LogP1 = N3.frac (6085415362198754302249) (1386554999123958436206889) := by simp only [q11EdgeS005G037082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge10 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6085415362198754302249 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1 * 1386554999123958436206889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P01LogP0 * (q11EdgeS005G037082P01LogY ^ 2)) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6085415362198754302249 : Int) * 1386554999123958436206889 = (6085415362198754302249 : Int) * 1386554999123958436206889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P01LogP0 * (q11EdgeS005G037082P01LogY ^ 2)) = q11EdgeS005G037082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P01LogY ^ 2) 0 q11EdgeS005G037082P01LogP0 q11EdgeS005G037082P01LogP1 q11EdgeS005G037082P01LogP0_exact hBridge19
theorem q11EdgeS005G037082P01LogP2_exact : (q11EdgeS005G037082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P01LogP2 := by
  have hBridge1 : q11EdgeS005G037082P01LogP2 = N3.frac (37032280130484596012378814770938486846458001) (1922534765595640379797134776283079369774011058321) := by simp only [q11EdgeS005G037082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P01LogP1 = N3.frac (6085415362198754302249) (1386554999123958436206889) := by simp only [q11EdgeS005G037082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge10 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge9.trans hBridge8
  have hInt11 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1922534765595640379797134776283079369774011058321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6085415362198754302249 : Int) * (6085415362198754302249 : Int) * (1922534765595640379797134776283079369774011058321 : Int) = (37032280130484596012378814770938486846458001 : Int) * 1386554999123958436206889 * 1386554999123958436206889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P01LogP1 * (q11EdgeS005G037082P01LogY ^ 2)) = N3.frac (37032280130484596012378814770938486846458001) (1922534765595640379797134776283079369774011058321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1922534765595640379797134776283079369774011058321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1922534765595640379797134776283079369774011058321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37032280130484596012378814770938486846458001 : Int) * 1922534765595640379797134776283079369774011058321 = (37032280130484596012378814770938486846458001 : Int) * 1922534765595640379797134776283079369774011058321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P01LogP1 * (q11EdgeS005G037082P01LogY ^ 2)) = q11EdgeS005G037082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P01LogY ^ 2) 1 q11EdgeS005G037082P01LogP1 q11EdgeS005G037082P01LogP2 q11EdgeS005G037082P01LogP1_exact hBridge19
theorem q11EdgeS005G037082P01LogP3_exact : (q11EdgeS005G037082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P01LogP3 := by
  have hBridge1 : q11EdgeS005G037082P01LogP3 = N3.frac (225356806403298650076117954125104578108937948289278986385838344249) (2665700190226242784310589314949465605959034361867745188648351319800973369) := by simp only [q11EdgeS005G037082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P01LogP2 = N3.frac (37032280130484596012378814770938486846458001) (1922534765595640379797134776283079369774011058321) := by simp only [q11EdgeS005G037082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge10 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge9.trans hBridge8
  have hInt11 : (1922534765595640379797134776283079369774011058321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2665700190226242784310589314949465605959034361867745188648351319800973369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37032280130484596012378814770938486846458001 : Int) * (6085415362198754302249 : Int) * (2665700190226242784310589314949465605959034361867745188648351319800973369 : Int) = (225356806403298650076117954125104578108937948289278986385838344249 : Int) * 1922534765595640379797134776283079369774011058321 * 1386554999123958436206889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P01LogP2 * (q11EdgeS005G037082P01LogY ^ 2)) = N3.frac (225356806403298650076117954125104578108937948289278986385838344249) (2665700190226242784310589314949465605959034361867745188648351319800973369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2665700190226242784310589314949465605959034361867745188648351319800973369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2665700190226242784310589314949465605959034361867745188648351319800973369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (225356806403298650076117954125104578108937948289278986385838344249 : Int) * 2665700190226242784310589314949465605959034361867745188648351319800973369 = (225356806403298650076117954125104578108937948289278986385838344249 : Int) * 2665700190226242784310589314949465605959034361867745188648351319800973369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P01LogP2 * (q11EdgeS005G037082P01LogY ^ 2)) = q11EdgeS005G037082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P01LogY ^ 2) 2 q11EdgeS005G037082P01LogP2 q11EdgeS005G037082P01LogP3 q11EdgeS005G037082P01LogP2_exact hBridge19
theorem q11EdgeS005G037082P01LogP4_exact : (q11EdgeS005G037082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P01LogP4 := by
  have hBridge1 : q11EdgeS005G037082P01LogP4 = N3.frac (1371389771662684207460821265844765104191416451700537445478842807487924223544119456916001) (3696139924923883900550377971634310101443743971991551237497211968102117827768154877301194463339041) := by simp only [q11EdgeS005G037082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P01LogP3 = N3.frac (225356806403298650076117954125104578108937948289278986385838344249) (2665700190226242784310589314949465605959034361867745188648351319800973369) := by simp only [q11EdgeS005G037082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge10 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge9.trans hBridge8
  have hInt11 : (2665700190226242784310589314949465605959034361867745188648351319800973369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3696139924923883900550377971634310101443743971991551237497211968102117827768154877301194463339041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (225356806403298650076117954125104578108937948289278986385838344249 : Int) * (6085415362198754302249 : Int) * (3696139924923883900550377971634310101443743971991551237497211968102117827768154877301194463339041 : Int) = (1371389771662684207460821265844765104191416451700537445478842807487924223544119456916001 : Int) * 2665700190226242784310589314949465605959034361867745188648351319800973369 * 1386554999123958436206889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P01LogP3 * (q11EdgeS005G037082P01LogY ^ 2)) = N3.frac (1371389771662684207460821265844765104191416451700537445478842807487924223544119456916001) (3696139924923883900550377971634310101443743971991551237497211968102117827768154877301194463339041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3696139924923883900550377971634310101443743971991551237497211968102117827768154877301194463339041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3696139924923883900550377971634310101443743971991551237497211968102117827768154877301194463339041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1371389771662684207460821265844765104191416451700537445478842807487924223544119456916001 : Int) * 3696139924923883900550377971634310101443743971991551237497211968102117827768154877301194463339041 = (1371389771662684207460821265844765104191416451700537445478842807487924223544119456916001 : Int) * 3696139924923883900550377971634310101443743971991551237497211968102117827768154877301194463339041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P01LogP3 * (q11EdgeS005G037082P01LogY ^ 2)) = q11EdgeS005G037082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P01LogY ^ 2) 3 q11EdgeS005G037082P01LogP3 q11EdgeS005G037082P01LogP4 q11EdgeS005G037082P01LogP3_exact hBridge19
theorem q11EdgeS005G037082P01LogP5_exact : (q11EdgeS005G037082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P01LogP5 := by
  have hBridge1 : q11EdgeS005G037082P01LogP5 = N3.frac (8345476384038340375415108976552326563025453487550850356565907196144666981341521239423626189533806596158386249) (5124901290364863641899158188194414679946628913928419981446490746169999010479937259214739716279023291433292681425626853449) := by simp only [q11EdgeS005G037082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P01LogP4 = N3.frac (1371389771662684207460821265844765104191416451700537445478842807487924223544119456916001) (3696139924923883900550377971634310101443743971991551237497211968102117827768154877301194463339041) := by simp only [q11EdgeS005G037082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge10 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge9.trans hBridge8
  have hInt11 : (3696139924923883900550377971634310101443743971991551237497211968102117827768154877301194463339041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5124901290364863641899158188194414679946628913928419981446490746169999010479937259214739716279023291433292681425626853449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1371389771662684207460821265844765104191416451700537445478842807487924223544119456916001 : Int) * (6085415362198754302249 : Int) * (5124901290364863641899158188194414679946628913928419981446490746169999010479937259214739716279023291433292681425626853449 : Int) = (8345476384038340375415108976552326563025453487550850356565907196144666981341521239423626189533806596158386249 : Int) * 3696139924923883900550377971634310101443743971991551237497211968102117827768154877301194463339041 * 1386554999123958436206889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P01LogP4 * (q11EdgeS005G037082P01LogY ^ 2)) = N3.frac (8345476384038340375415108976552326563025453487550850356565907196144666981341521239423626189533806596158386249) (5124901290364863641899158188194414679946628913928419981446490746169999010479937259214739716279023291433292681425626853449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5124901290364863641899158188194414679946628913928419981446490746169999010479937259214739716279023291433292681425626853449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5124901290364863641899158188194414679946628913928419981446490746169999010479937259214739716279023291433292681425626853449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8345476384038340375415108976552326563025453487550850356565907196144666981341521239423626189533806596158386249 : Int) * 5124901290364863641899158188194414679946628913928419981446490746169999010479937259214739716279023291433292681425626853449 = (8345476384038340375415108976552326563025453487550850356565907196144666981341521239423626189533806596158386249 : Int) * 5124901290364863641899158188194414679946628913928419981446490746169999010479937259214739716279023291433292681425626853449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P01LogP4 * (q11EdgeS005G037082P01LogY ^ 2)) = q11EdgeS005G037082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P01LogY ^ 2) 4 q11EdgeS005G037082P01LogP4 q11EdgeS005G037082P01LogP5 q11EdgeS005G037082P01LogP4_exact hBridge19
theorem q11EdgeS005G037082P01LogP6_exact : (q11EdgeS005G037082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P01LogP6 := by
  have hBridge1 : q11EdgeS005G037082P01LogP6 = N3.frac (50785690192293827453180999194995220561842710017830132846354322087410973363181281987576817995448406772825368221410530920809831374001) (7105957504172226966296919709198128451093031619864370395808542661334245123931199487415561725400090886572975594435711369219460786191605759847210161) := by simp only [q11EdgeS005G037082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P01LogP5 = N3.frac (8345476384038340375415108976552326563025453487550850356565907196144666981341521239423626189533806596158386249) (5124901290364863641899158188194414679946628913928419981446490746169999010479937259214739716279023291433292681425626853449) := by simp only [q11EdgeS005G037082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge10 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge9.trans hBridge8
  have hInt11 : (5124901290364863641899158188194414679946628913928419981446490746169999010479937259214739716279023291433292681425626853449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7105957504172226966296919709198128451093031619864370395808542661334245123931199487415561725400090886572975594435711369219460786191605759847210161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8345476384038340375415108976552326563025453487550850356565907196144666981341521239423626189533806596158386249 : Int) * (6085415362198754302249 : Int) * (7105957504172226966296919709198128451093031619864370395808542661334245123931199487415561725400090886572975594435711369219460786191605759847210161 : Int) = (50785690192293827453180999194995220561842710017830132846354322087410973363181281987576817995448406772825368221410530920809831374001 : Int) * 5124901290364863641899158188194414679946628913928419981446490746169999010479937259214739716279023291433292681425626853449 * 1386554999123958436206889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P01LogP5 * (q11EdgeS005G037082P01LogY ^ 2)) = N3.frac (50785690192293827453180999194995220561842710017830132846354322087410973363181281987576817995448406772825368221410530920809831374001) (7105957504172226966296919709198128451093031619864370395808542661334245123931199487415561725400090886572975594435711369219460786191605759847210161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7105957504172226966296919709198128451093031619864370395808542661334245123931199487415561725400090886572975594435711369219460786191605759847210161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7105957504172226966296919709198128451093031619864370395808542661334245123931199487415561725400090886572975594435711369219460786191605759847210161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50785690192293827453180999194995220561842710017830132846354322087410973363181281987576817995448406772825368221410530920809831374001 : Int) * 7105957504172226966296919709198128451093031619864370395808542661334245123931199487415561725400090886572975594435711369219460786191605759847210161 = (50785690192293827453180999194995220561842710017830132846354322087410973363181281987576817995448406772825368221410530920809831374001 : Int) * 7105957504172226966296919709198128451093031619864370395808542661334245123931199487415561725400090886572975594435711369219460786191605759847210161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P01LogP5 * (q11EdgeS005G037082P01LogY ^ 2)) = q11EdgeS005G037082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P01LogY ^ 2) 5 q11EdgeS005G037082P01LogP5 q11EdgeS005G037082P01LogP6 q11EdgeS005G037082P01LogP5_exact hBridge19
def q11EdgeS005G037082P01LogPositive : QI := ⟨((-1378350915337 : Rat) / 1099511627776), ((-1378350915335 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082P01LogPositive_exact : logPos q11EdgeS005G037082P01LogArgument q11EdgeS005G037082P01LogK = q11EdgeS005G037082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082P01LogArgument q11EdgeS005G037082P01LogK q11EdgeS005G037082P01LogDown q11EdgeS005G037082P01LogUp q11EdgeS005G037082P01LogY q11EdgeS005G037082P01LogH0 q11EdgeS005G037082P01LogP6 q11EdgeS005G037082P01LogPositive
    q11EdgeS005G037082P01LogDown_exact q11EdgeS005G037082P01LogUp_exact q11EdgeS005G037082P01LogY_exact q11EdgeS005G037082P01LogH0_exact q11EdgeS005G037082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P01LogDown = N3.frac (627764886195) (549755813888) := by simp only [q11EdgeS005G037082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P01LogUp = N3.frac (1255529772391) (1099511627776) := by simp only [q11EdgeS005G037082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P01LogY = N3.frac (78009072307) (1177520700083) := by simp only [q11EdgeS005G037082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082P01LogH0 = N3.frac (2540547212653832741788420672403587539057851289377902236199065373374923407783225173956064506752610115805401294267811969447636) (2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255) := by simp only [q11EdgeS005G037082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P01LogP6 = N3.frac (50785690192293827453180999194995220561842710017830132846354322087410973363181281987576817995448406772825368221410530920809831374001) (7105957504172226966296919709198128451093031619864370395808542661334245123931199487415561725400090886572975594435711369219460786191605759847210161) := by simp only [q11EdgeS005G037082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (627764886195 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1177520700083 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1177520700083 ≤ (78009072307 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G037082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (78009072307 : Int) * (2540547212653832741788420672403587539057851289377902236199065373374923407783225173956064506752610115805401294267811969447636 : Int) * (2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165 : Int) = (198185731211260143714856968728865019820568107889133956591629883557424352738348459176801289348420652284843193105689128547320711574216252 : Int) * 1177520700083 * 2536826138730607502740083303156235266573581312394567890816012919354149510187568943311296159558116529259479877305685292457255 := by decide +kernel
  have hBridge21 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogH0) = N3.frac (198185731211260143714856968728865019820568107889133956591629883557424352738348459176801289348420652284843193105689128547320711574216252) (2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (198185731211260143714856968728865019820568107889133956591629883557424352738348459176801289348420652284843193105689128547320711574216252 : Int) * (2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165 : Int) = (396371462422520287429713937457730039641136215778267913183259767114848705476696918353602578696841304569686386211378257094641423148432504 : Int) * 1 * 2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogH0)) = N3.frac (396371462422520287429713937457730039641136215778267913183259767114848705476696918353602578696841304569686386211378257094641423148432504) (2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (7105957504172226966296919709198128451093031619864370395808542661334245123931199487415561725400090886572975594435711369219460786191605759847210161 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8367412055072928090759120142021420988284427019585548957980494963406272293193795117547502991241814424029238366628411930819421962224105193713222079895151143363 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (78009072307 : Int) * (50785690192293827453180999194995220561842710017830132846354322087410973363181281987576817995448406772825368221410530920809831374001 : Int) * (8367412055072928090759120142021420988284427019585548957980494963406272293193795117547502991241814424029238366628411930819421962224105193713222079895151143363 : Int) = (3961744578371549919984978223360890953328201130941744092454670033058809795513659598117836670723913560829282672267914092132713426650921168890307 : Int) * 1177520700083 * 7105957504172226966296919709198128451093031619864370395808542661334245123931199487415561725400090886572975594435711369219460786191605759847210161 := by decide +kernel
  have hBridge31 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogP6) = N3.frac (3961744578371549919984978223360890953328201130941744092454670033058809795513659598117836670723913560829282672267914092132713426650921168890307) (8367412055072928090759120142021420988284427019585548957980494963406272293193795117547502991241814424029238366628411930819421962224105193713222079895151143363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1177520700083 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (78009072307 : Int) * (78009072307 : Int) * (1386554999123958436206889 : Int) = (6085415362198754302249 : Int) * 1177520700083 * 1177520700083 := by decide +kernel
  have hBridge36 : (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) = N3.frac (6085415362198754302249) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G037082P01LogY ^ 2) = (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogY) := pow_two q11EdgeS005G037082P01LogY
  have hBridge38 : (q11EdgeS005G037082P01LogY ^ 2) = N3.frac (6085415362198754302249) (1386554999123958436206889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1386554999123958436206889 - (6085415362198754302249 : Int) * 1) * (1386554999123958436206889 : Int) = (1380469583761759681904640 : Int) * 1 * 1386554999123958436206889 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G037082P01LogY ^ 2)) = N3.frac (1380469583761759681904640) (1386554999123958436206889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8367412055072928090759120142021420988284427019585548957980494963406272293193795117547502991241814424029238366628411930819421962224105193713222079895151143363 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1386554999123958436206889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8330688536789153430421978356640779355651134717539644547540582104972753773906015704844273595925669403994224430858071758807329349193420910516173714156819578880 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1380469583761759681904640 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3961744578371549919984978223360890953328201130941744092454670033058809795513659598117836670723913560829282672267914092132713426650921168890307 : Int) * 1386554999123958436206889 * (8330688536789153430421978356640779355651134717539644547540582104972753773906015704844273595925669403994224430858071758807329349193420910516173714156819578880 : Int) = (3961744578371549919984978223360890953328201130941744092454670033058809795513659598117836670723913560829282672267914092132713426650921168890307 : Int) * 8367412055072928090759120142021420988284427019585548957980494963406272293193795117547502991241814424029238366628411930819421962224105193713222079895151143363 * (1380469583761759681904640 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogP6) / ((1 : Rat) - (q11EdgeS005G037082P01LogY ^ 2))) = N3.frac (3961744578371549919984978223360890953328201130941744092454670033058809795513659598117836670723913560829282672267914092132713426650921168890307) (8330688536789153430421978356640779355651134717539644547540582104972753773906015704844273595925669403994224430858071758807329349193420910516173714156819578880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (8330688536789153430421978356640779355651134717539644547540582104972753773906015704844273595925669403994224430858071758807329349193420910516173714156819578880 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4165344268394576715210989178320389677825567358769822273770291052486376886953007852422136797962834701997112215429035879403664674596710455258086857078409789440 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (3961744578371549919984978223360890953328201130941744092454670033058809795513659598117836670723913560829282672267914092132713426650921168890307 : Int) * (4165344268394576715210989178320389677825567358769822273770291052486376886953007852422136797962834701997112215429035879403664674596710455258086857078409789440 : Int) = (3961744578371549919984978223360890953328201130941744092454670033058809795513659598117836670723913560829282672267914092132713426650921168890307 : Int) * 1 * 8330688536789153430421978356640779355651134717539644547540582104972753773906015704844273595925669403994224430858071758807329349193420910516173714156819578880 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogP6) / ((1 : Rat) - (q11EdgeS005G037082P01LogY ^ 2)))) = N3.frac (3961744578371549919984978223360890953328201130941744092454670033058809795513659598117836670723913560829282672267914092132713426650921168890307) (4165344268394576715210989178320389677825567358769822273770291052486376886953007852422136797962834701997112215429035879403664674596710455258086857078409789440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS005G037082P01LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G037082P01LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G037082P01LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G037082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1255529772391 : Int) * 549755813888 - (627764886195 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G037082P01LogUp - q11EdgeS005G037082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1255529772390 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (627764886195 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1255529772390 : Int) = (1 : Int) * 1099511627776 * (627764886195 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G037082P01LogUp - q11EdgeS005G037082P01LogDown) / q11EdgeS005G037082P01LogDown) = N3.frac (1) (1255529772390) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4165344268394576715210989178320389677825567358769822273770291052486376886953007852422136797962834701997112215429035879403664674596710455258086857078409789440 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((396371462422520287429713937457730039641136215778267913183259767114848705476696918353602578696841304569686386211378257094641423148432504 : Int) * 4165344268394576715210989178320389677825567358769822273770291052486376886953007852422136797962834701997112215429035879403664674596710455258086857078409789440 - (3961744578371549919984978223360890953328201130941744092454670033058809795513659598117836670723913560829282672267914092132713426650921168890307 : Int) * 2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165) * (137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520 : Int) = (18239291591515087600035359145051194485366748550749663764167105982790957171793947961508452340650450274882440266950391101106809461010107277308860817403733433821 : Int) * 2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165 * 4165344268394576715210989178320389677825567358769822273770291052486376886953007852422136797962834701997112215429035879403664674596710455258086857078409789440 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogP6) / ((1 : Rat) - (q11EdgeS005G037082P01LogY ^ 2))))) = N3.frac (18239291591515087600035359145051194485366748550749663764167105982790957171793947961508452340650450274882440266950391101106809461010107277308860817403733433821) (137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G037082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (13108860097601035270878090179879461228203174861851132873002968285756152846283842003815699990537027851667852698245829011947720934075493337966620090826752000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((18239291591515087600035359145051194485366748550749663764167105982790957171793947961508452340650450274882440266950391101106809461010107277308860817403733433821 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520) * (13108860097601035270878090179879461228203174861851132873002968285756152846283842003815699990537027851667852698245829011947720934075493337966620090826752000000000000000000000 : Int) = (-16433304439986612695146658707877669147306543266520684926206585098254523711571105807622972083539227025187115391048877525980399995559185456151384869754904393604417809251322547 : Int) * 137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogP6) / ((1 : Rat) - (q11EdgeS005G037082P01LogY ^ 2))))) + ((q11EdgeS005G037082P01LogK : Rat) * L2.hi)) = N3.frac (-16433304439986612695146658707877669147306543266520684926206585098254523711571105807622972083539227025187115391048877525980399995559185456151384869754904393604417809251322547) (13108860097601035270878090179879461228203174861851132873002968285756152846283842003815699990537027851667852698245829011947720934075493337966620090826752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (4165344268394576715210989178320389677825567358769822273770291052486376886953007852422136797962834701997112215429035879403664674596710455258086857078409789440 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((396371462422520287429713937457730039641136215778267913183259767114848705476696918353602578696841304569686386211378257094641423148432504 : Int) * 4165344268394576715210989178320389677825567358769822273770291052486376886953007852422136797962834701997112215429035879403664674596710455258086857078409789440 + (3961744578371549919984978223360890953328201130941744092454670033058809795513659598117836670723913560829282672267914092132713426650921168890307 : Int) * 2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165) * (137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520 : Int) = (18239291591515349075177531667345913493929490369552583425441748137901059180016129842954956242183926052102708045245405833763179143340188036395019778200880194083 : Int) * 2987165290866918627566395231918269274622377595603377507919944238944670751447117722771745994005022647458516898689441489370343506952452165 * 4165344268394576715210989178320389677825567358769822273770291052486376886953007852422136797962834701997112215429035879403664674596710455258086857078409789440 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogP6) / ((1 : Rat) - (q11EdgeS005G037082P01LogY ^ 2))))) = N3.frac (18239291591515349075177531667345913493929490369552583425441748137901059180016129842954956242183926052102708045245405833763179143340188036395019778200880194083) (137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1255529772390 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((18239291591515349075177531667345913493929490369552583425441748137901059180016129842954956242183926052102708045245405833763179143340188036395019778200880194083 : Int) * 1255529772390 + (1 : Int) * 137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520) * (137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520 : Int) = (18239291591624829840890766807558742264828257745590341330703654226721608654084703457299089492682201410115043698199634463920273513109584576082671879966677705251 : Int) * 137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520 * 1255529772390 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogP6) / ((1 : Rat) - (q11EdgeS005G037082P01LogY ^ 2))))) + ((q11EdgeS005G037082P01LogUp - q11EdgeS005G037082P01LogDown) / q11EdgeS005G037082P01LogDown)) = N3.frac (18239291591624829840890766807558742264828257745590341330703654226721608654084703457299089492682201410115043698199634463920273513109584576082671879966677705251) (137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G037082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (13108860097601035270878090179879461228203174861851132873002968285756152846283842003815699990537027851667852698245829011947720934075493337966620090826752000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((18239291591624829840890766807558742264828257745590341330703654226721608654084703457299089492682201410115043698199634463920273513109584576082671879966677705251 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520) * (13108860097601035270878090179879461228203174861851132873002968285756152846283842003815699990537027851667852698245829011947720934075493337966620090826752000000000000000000000 : Int) = (-16433304439976146859467573893403411693133890594648562801985447508837117653034614918526260159313357879460676443379391436927696762000741083324383972243772424011652598854825293 : Int) * 137456360857021031601962642884572859368243722839404135034419604732050437269449259129930514332773545165904703109158184020320934261691445023516866283587523051520 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogP6) / ((1 : Rat) - (q11EdgeS005G037082P01LogY ^ 2))))) + ((q11EdgeS005G037082P01LogUp - q11EdgeS005G037082P01LogDown) / q11EdgeS005G037082P01LogDown)) + ((q11EdgeS005G037082P01LogK : Rat) * L2.lo)) = N3.frac (-16433304439976146859467573893403411693133890594648562801985447508837117653034614918526260159313357879460676443379391436927696762000741083324383972243772424011652598854825293) (13108860097601035270878090179879461228203174861851132873002968285756152846283842003815699990537027851667852698245829011947720934075493337966620090826752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (13108860097601035270878090179879461228203174861851132873002968285756152846283842003815699990537027851667852698245829011947720934075493337966620090826752000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1378350915337 : Int) * 13108860097601035270878090179879461228203174861851132873002968285756152846283842003815699990537027851667852698245829011947720934075493337966620090826752000000000000000000000 ≤ (-16433304439986612695146658707877669147306543266520684926206585098254523711571105807622972083539227025187115391048877525980399995559185456151384869754904393604417809251322547 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-16433304439986612695146658707877669147306543266520684926206585098254523711571105807622972083539227025187115391048877525980399995559185456151384869754904393604417809251322547 : Int) * 1099511627776 < ((-1378350915337 : Int)+1) * 13108860097601035270878090179879461228203174861851132873002968285756152846283842003815699990537027851667852698245829011947720934075493337966620090826752000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogP6) / ((1 : Rat) - (q11EdgeS005G037082P01LogY ^ 2))))) + ((q11EdgeS005G037082P01LogK : Rat) * L2.hi))) = N3.frac (-1378350915337) 1099511627776 := root129_rdn_cert (-1378350915337 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (13108860097601035270878090179879461228203174861851132873002968285756152846283842003815699990537027851667852698245829011947720934075493337966620090826752000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1378350915335 : Int)-1) * 13108860097601035270878090179879461228203174861851132873002968285756152846283842003815699990537027851667852698245829011947720934075493337966620090826752000000000000000000000 < (-16433304439976146859467573893403411693133890594648562801985447508837117653034614918526260159313357879460676443379391436927696762000741083324383972243772424011652598854825293 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-16433304439976146859467573893403411693133890594648562801985447508837117653034614918526260159313357879460676443379391436927696762000741083324383972243772424011652598854825293 : Int) * 1099511627776 ≤ (-1378350915335 : Int) * 13108860097601035270878090179879461228203174861851132873002968285756152846283842003815699990537027851667852698245829011947720934075493337966620090826752000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogP6) / ((1 : Rat) - (q11EdgeS005G037082P01LogY ^ 2))))) + ((q11EdgeS005G037082P01LogUp - q11EdgeS005G037082P01LogDown) / q11EdgeS005G037082P01LogDown)) + ((q11EdgeS005G037082P01LogK : Rat) * L2.lo))) = N3.frac (-1378350915335) 1099511627776 := root129_rup_cert (-1378350915335 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G037082P01LogPositive.lo = N3.frac (-1378350915337) (1099511627776) := by simp only [q11EdgeS005G037082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G037082P01LogPositive.hi = N3.frac (-1378350915335) (1099511627776) := by simp only [q11EdgeS005G037082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1378350915337 : Int) * 1099511627776 = (-1378350915337 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogP6) / ((1 : Rat) - (q11EdgeS005G037082P01LogY ^ 2))))) + ((q11EdgeS005G037082P01LogK : Rat) * L2.hi))) = q11EdgeS005G037082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1378350915335 : Int) * 1099511627776 = (-1378350915335 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P01LogY * q11EdgeS005G037082P01LogP6) / ((1 : Rat) - (q11EdgeS005G037082P01LogY ^ 2))))) + ((q11EdgeS005G037082P01LogUp - q11EdgeS005G037082P01LogDown) / q11EdgeS005G037082P01LogDown)) + ((q11EdgeS005G037082P01LogK : Rat) * L2.lo))) = q11EdgeS005G037082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G037082P01LogValue : QI := ⟨((-1378350915337 : Rat) / 1099511627776), ((-1378350915335 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082P01LogValue_exact : logI q11EdgeS005G037082P01LogArgument = q11EdgeS005G037082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082P01LogArgument q11EdgeS005G037082P01LogK q11EdgeS005G037082P01LogPositive q11EdgeS005G037082P01LogValue q11EdgeS005G037082P01LogK_exact q11EdgeS005G037082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P01LogArgument = N3.frac (49292155052389381856508885255793955808769) (172667502850364747738587414440870006250000) := by simp only [q11EdgeS005G037082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (172667502850364747738587414440870006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 172667502850364747738587414440870006250000 < (49292155052389381856508885255793955808769 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P01LogPositive.lo = N3.frac (-1378350915337) (1099511627776) := by simp only [q11EdgeS005G037082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082P01LogPositive.hi = N3.frac (-1378350915335) (1099511627776) := by simp only [q11EdgeS005G037082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082P01LogValue.lo = N3.frac (-1378350915337) (1099511627776) := by simp only [q11EdgeS005G037082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082P01LogValue.hi = N3.frac (-1378350915335) (1099511627776) := by simp only [q11EdgeS005G037082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1378350915337 : Int) * 1099511627776 = (-1378350915337 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P01LogPositive.lo = q11EdgeS005G037082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1378350915335 : Int) * 1099511627776 = (-1378350915335 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082P01LogPositive.hi = q11EdgeS005G037082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082P01AtanMagnitude : Rat := ((214243135884101946113 : Rat) / 58241169106875000000)
def q11EdgeS005G037082P01AtanReduced : Rat := ((58241169106875000000 : Rat) / 214243135884101946113)
def q11EdgeS005G037082P01AtanRatio : Rat := ((18721540543398053887 : Rat) / 915213712643282784452)
def q11EdgeS005G037082P01AtanDown : Rat := ((22491524365 : Rat) / 1099511627776)
def q11EdgeS005G037082P01AtanUp : Rat := ((11245762183 : Rat) / 549755813888)
def q11EdgeS005G037082P01AtanIndex : Nat := 1
theorem q11EdgeS005G037082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082P01AtanArgument = q11EdgeS005G037082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082P01AtanArgument = N3.frac (-214243135884101946113) (58241169106875000000) := by simp only [q11EdgeS005G037082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (58241169106875000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-214243135884101946113 : Int) * 1 < (0 : Int) * 58241169106875000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G037082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G037082P01AtanArgument) = N3.frac (214243135884101946113) (58241169106875000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-214243135884101946113) (58241169106875000000))
  have hBridge8 : q11EdgeS005G037082P01AtanMagnitude = N3.frac (214243135884101946113) (58241169106875000000) := by simp only [q11EdgeS005G037082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (58241169106875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (58241169106875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (214243135884101946113 : Int) * 58241169106875000000 = (214243135884101946113 : Int) * 58241169106875000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G037082P01AtanArgument) = q11EdgeS005G037082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G037082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082P01AtanMagnitude = q11EdgeS005G037082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G037082P01AtanMagnitude = N3.frac (214243135884101946113) (58241169106875000000) := by simp only [q11EdgeS005G037082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (58241169106875000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 58241169106875000000 < (214243135884101946113 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (58241169106875000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (214243135884101946113 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (214243135884101946113 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 58241169106875000000 * (214243135884101946113 : Int) = (58241169106875000000 : Int) * 1 * (214243135884101946113 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082P01AtanMagnitude) = N3.frac (58241169106875000000) (214243135884101946113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082P01AtanReduced = N3.frac (58241169106875000000) (214243135884101946113) := by simp only [q11EdgeS005G037082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (214243135884101946113 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (214243135884101946113 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (58241169106875000000 : Int) * 214243135884101946113 = (58241169106875000000 : Int) * 214243135884101946113 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082P01AtanMagnitude) = q11EdgeS005G037082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082P01AtanIndex_exact : atIdx q11EdgeS005G037082P01AtanReduced = q11EdgeS005G037082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G037082P01AtanReduced = N3.frac (58241169106875000000) (214243135884101946113) := by simp only [q11EdgeS005G037082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (214243135884101946113 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 214243135884101946113 ≤ (58241169106875000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G037082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (214243135884101946113 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (58241169106875000000 : Int) * 8 < (3 : Int) * 214243135884101946113 := by decide +kernel
  have hBridge25 : q11EdgeS005G037082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G037082P01AtanIndex]
theorem q11EdgeS005G037082P01AtanRatio_exact : (q11EdgeS005G037082P01AtanReduced - (q11EdgeS005G037082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082P01AtanReduced * ((q11EdgeS005G037082P01AtanIndex : Rat) / 4)) = q11EdgeS005G037082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G037082P01AtanReduced = N3.frac (58241169106875000000) (214243135884101946113) := by simp only [q11EdgeS005G037082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G037082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G037082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G037082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (214243135884101946113 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (856972543536407784452 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((58241169106875000000 : Int) * 4 - (1 : Int) * 214243135884101946113) * (856972543536407784452 : Int) = (18721540543398053887 : Int) * 214243135884101946113 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082P01AtanReduced - ((q11EdgeS005G037082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (18721540543398053887) (856972543536407784452) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (214243135884101946113 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (214243135884101946113 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58241169106875000000 : Int) * (1 : Int) * (214243135884101946113 : Int) = (14560292276718750000 : Int) * 214243135884101946113 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P01AtanReduced * ((q11EdgeS005G037082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (14560292276718750000) (214243135884101946113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (214243135884101946113 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (214243135884101946113 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 214243135884101946113 + (14560292276718750000 : Int) * 1) * (214243135884101946113 : Int) = (228803428160820696113 : Int) * 1 * 214243135884101946113 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082P01AtanReduced * ((q11EdgeS005G037082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (228803428160820696113) (214243135884101946113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (856972543536407784452 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (214243135884101946113 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (915213712643282784452 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (228803428160820696113 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (18721540543398053887 : Int) * 214243135884101946113 * (915213712643282784452 : Int) = (18721540543398053887 : Int) * 856972543536407784452 * (228803428160820696113 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082P01AtanReduced - ((q11EdgeS005G037082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P01AtanReduced * ((q11EdgeS005G037082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18721540543398053887) (915213712643282784452) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082P01AtanRatio = N3.frac (18721540543398053887) (915213712643282784452) := by simp only [q11EdgeS005G037082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (915213712643282784452 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (915213712643282784452 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (18721540543398053887 : Int) * 915213712643282784452 = (18721540543398053887 : Int) * 915213712643282784452 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082P01AtanReduced - ((q11EdgeS005G037082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P01AtanReduced * ((q11EdgeS005G037082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082P01AtanDown_exact : rdn q11EdgeS005G037082P01AtanRatio = q11EdgeS005G037082P01AtanDown := by
  have hBridge1 : q11EdgeS005G037082P01AtanRatio = N3.frac (18721540543398053887) (915213712643282784452) := by simp only [q11EdgeS005G037082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (915213712643282784452 : Nat) := by decide +kernel
  have hInt3 : (22491524365 : Int) * 915213712643282784452 ≤ (18721540543398053887 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (18721540543398053887 : Int) * 1099511627776 < ((22491524365 : Int)+1) * 915213712643282784452 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082P01AtanRatio) = N3.frac (22491524365) 1099511627776 := root129_rdn_cert (22491524365 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22491524365 : Int) * 1099511627776 = (22491524365 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082P01AtanRatio) = q11EdgeS005G037082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082P01AtanUp_exact : rup q11EdgeS005G037082P01AtanRatio = q11EdgeS005G037082P01AtanUp := by
  have hBridge1 : q11EdgeS005G037082P01AtanRatio = N3.frac (18721540543398053887) (915213712643282784452) := by simp only [q11EdgeS005G037082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (915213712643282784452 : Nat) := by decide +kernel
  have hInt3 : ((22491524366 : Int)-1) * 915213712643282784452 < (18721540543398053887 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (18721540543398053887 : Int) * 1099511627776 ≤ (22491524366 : Int) * 915213712643282784452 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082P01AtanRatio) = N3.frac (22491524366) 1099511627776 := root129_rup_cert (22491524366 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P01AtanUp = N3.frac (11245762183) (549755813888) := by simp only [q11EdgeS005G037082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22491524366 : Int) * 549755813888 = (11245762183 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082P01AtanRatio) = q11EdgeS005G037082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082P01AtanH0 : Rat := ((1789249625982444290215032395138013134442329438040319963850469048802633768394188437116966240057249276293177200156032498355593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G037082P01AtanH1 : Rat := ((493289162661527451312731712915836818385159340606492793915683020603177195629452083512661688768983071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G037082P01AtanH2 : Rat := ((1224059167653240436094593320910562923952680967585385894413053705166940620893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G037082P01AtanH3 : Rat := ((144641588275186854163486911905172935676394208538799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G037082P01AtanH4 : Rat := ((13293631197746568423888911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G037082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P01AtanP1 : Rat := ((505868668261388653225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G037082P01AtanP2 : Rat := ((255903109528550883742813336634779302900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G037082P01AtanP3 : Rat := ((129453365221156312684957417363488933767841220797798704760765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G037082P01AtanP4 : Rat := ((65486401466381510108333015208316221798994662285243569629430228861003422538625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G037082P01AtanP5 : Rat := ((33127518699029063582180086145113560339355213585305602057708640929379238349136815245935338898258291015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G037082P01AtanP6 : Rat := ((16758173767082082785029959759232798304492965327042882529816384290947607752507911125580546780991194586080275924264336181640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G037082P01AtanH6_exact : hsum (-q11EdgeS005G037082P01AtanDown ^ 2) 6 0 = q11EdgeS005G037082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22491524365 : Int) * (22491524365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01AtanDown ^ 2) = (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) := pow_two q11EdgeS005G037082P01AtanDown
  have hBridge8 : (q11EdgeS005G037082P01AtanDown ^ 2) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P01AtanDown ^ 2)) = N3.frac (-505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082P01AtanH5_exact : hsum (-q11EdgeS005G037082P01AtanDown ^ 2) 5 1 = q11EdgeS005G037082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22491524365 : Int) * (22491524365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01AtanDown ^ 2) = (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) := pow_two q11EdgeS005G037082P01AtanDown
  have hBridge8 : (q11EdgeS005G037082P01AtanDown ^ 2) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P01AtanDown ^ 2)) = N3.frac (-505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-505868668261388653225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH6)) = q11EdgeS005G037082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P01AtanDown ^ 2) 5 0 q11EdgeS005G037082P01AtanH6 q11EdgeS005G037082P01AtanH5 q11EdgeS005G037082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_67b2dd5a0e988448 : q11EdgeS005G037082P01AtanH4 = N3.frac (13293631197746568423888911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanH4_exact : hsum (-q11EdgeS005G037082P01AtanDown ^ 2) 4 2 = q11EdgeS005G037082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22491524365 : Int) * (22491524365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01AtanDown ^ 2) = (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) := pow_two q11EdgeS005G037082P01AtanDown
  have hBridge8 : (q11EdgeS005G037082P01AtanDown ^ 2) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P01AtanDown ^ 2)) = N3.frac (-505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P01AtanH4 = N3.frac (13293631197746568423888911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67b2dd5a0e988448
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-505868668261388653225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-505868668261388653225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH5) = N3.frac (-505868668261388653225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-505868668261388653225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293631197746568423888911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH5)) = N3.frac (13293631197746568423888911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293631197746568423888911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293631197746568423888911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH5)) = q11EdgeS005G037082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P01AtanDown ^ 2) 4 1 q11EdgeS005G037082P01AtanH5 q11EdgeS005G037082P01AtanH4 q11EdgeS005G037082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_578ee9a444e53b7c : q11EdgeS005G037082P01AtanH3 = N3.frac (144641588275186854163486911905172935676394208538799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanH3_exact : hsum (-q11EdgeS005G037082P01AtanDown ^ 2) 3 3 = q11EdgeS005G037082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22491524365 : Int) * (22491524365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01AtanDown ^ 2) = (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) := pow_two q11EdgeS005G037082P01AtanDown
  have hBridge8 : (q11EdgeS005G037082P01AtanDown ^ 2) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P01AtanDown ^ 2)) = N3.frac (-505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P01AtanH3 = N3.frac (144641588275186854163486911905172935676394208538799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_578ee9a444e53b7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P01AtanH4 = N3.frac (13293631197746568423888911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67b2dd5a0e988448
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-505868668261388653225 : Int) * (13293631197746568423888911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6724831510362105525412361962726181363301887975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH4) = N3.frac (-6724831510362105525412361962726181363301887975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6724831510362105525412361962726181363301887975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144641588275186854163486911905172935676394208538799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH4)) = N3.frac (144641588275186854163486911905172935676394208538799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144641588275186854163486911905172935676394208538799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144641588275186854163486911905172935676394208538799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH4)) = q11EdgeS005G037082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P01AtanDown ^ 2) 3 2 q11EdgeS005G037082P01AtanH4 q11EdgeS005G037082P01AtanH3 q11EdgeS005G037082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3e2ab2bea6bef817 : q11EdgeS005G037082P01AtanH2 = N3.frac (1224059167653240436094593320910562923952680967585385894413053705166940620893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanH2_exact : hsum (-q11EdgeS005G037082P01AtanDown ^ 2) 2 4 = q11EdgeS005G037082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22491524365 : Int) * (22491524365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01AtanDown ^ 2) = (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) := pow_two q11EdgeS005G037082P01AtanDown
  have hBridge8 : (q11EdgeS005G037082P01AtanDown ^ 2) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P01AtanDown ^ 2)) = N3.frac (-505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P01AtanH2 = N3.frac (1224059167653240436094593320910562923952680967585385894413053705166940620893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e2ab2bea6bef817
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P01AtanH3 = N3.frac (144641588275186854163486911905172935676394208538799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_578ee9a444e53b7c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-505868668261388653225 : Int) * (144641588275186854163486911905172935676394208538799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-73169647635980861326369420855921503153074589883608713043878465768976775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH3) = N3.frac (-73169647635980861326369420855921503153074589883608713043878465768976775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-73169647635980861326369420855921503153074589883608713043878465768976775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224059167653240436094593320910562923952680967585385894413053705166940620893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH3)) = N3.frac (1224059167653240436094593320910562923952680967585385894413053705166940620893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224059167653240436094593320910562923952680967585385894413053705166940620893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224059167653240436094593320910562923952680967585385894413053705166940620893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH3)) = q11EdgeS005G037082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P01AtanDown ^ 2) 2 3 q11EdgeS005G037082P01AtanH3 q11EdgeS005G037082P01AtanH2 q11EdgeS005G037082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_45a6355579efd88c : q11EdgeS005G037082P01AtanH1 = N3.frac (493289162661527451312731712915836818385159340606492793915683020603177195629452083512661688768983071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanH1_exact : hsum (-q11EdgeS005G037082P01AtanDown ^ 2) 1 5 = q11EdgeS005G037082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22491524365 : Int) * (22491524365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01AtanDown ^ 2) = (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) := pow_two q11EdgeS005G037082P01AtanDown
  have hBridge8 : (q11EdgeS005G037082P01AtanDown ^ 2) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P01AtanDown ^ 2)) = N3.frac (-505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P01AtanH1 = N3.frac (493289162661527451312731712915836818385159340606492793915683020603177195629452083512661688768983071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45a6355579efd88c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P01AtanH2 = N3.frac (1224059167653240436094593320910562923952680967585385894413053705166940620893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e2ab2bea6bef817
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-505868668261388653225 : Int) * (1224059167653240436094593320910562923952680967585385894413053705166940620893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-123842636202777720518301209329720088065404057893995942083590803755561025875883542642553313365985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH2) = N3.frac (-123842636202777720518301209329720088065404057893995942083590803755561025875883542642553313365985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-123842636202777720518301209329720088065404057893995942083590803755561025875883542642553313365985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493289162661527451312731712915836818385159340606492793915683020603177195629452083512661688768983071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH2)) = N3.frac (493289162661527451312731712915836818385159340606492793915683020603177195629452083512661688768983071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493289162661527451312731712915836818385159340606492793915683020603177195629452083512661688768983071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493289162661527451312731712915836818385159340606492793915683020603177195629452083512661688768983071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH2)) = q11EdgeS005G037082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P01AtanDown ^ 2) 1 4 q11EdgeS005G037082P01AtanH2 q11EdgeS005G037082P01AtanH1 q11EdgeS005G037082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1186520c36588d10 : q11EdgeS005G037082P01AtanH0 = N3.frac (1789249625982444290215032395138013134442329438040319963850469048802633768394188437116966240057249276293177200156032498355593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanH0_exact : hsum (-q11EdgeS005G037082P01AtanDown ^ 2) 0 6 = q11EdgeS005G037082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22491524365 : Int) * (22491524365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P01AtanDown ^ 2) = (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) := pow_two q11EdgeS005G037082P01AtanDown
  have hBridge8 : (q11EdgeS005G037082P01AtanDown ^ 2) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P01AtanDown ^ 2)) = N3.frac (-505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P01AtanH0 = N3.frac (1789249625982444290215032395138013134442329438040319963850469048802633768394188437116966240057249276293177200156032498355593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1186520c36588d10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P01AtanH1 = N3.frac (493289162661527451312731712915836818385159340606492793915683020603177195629452083512661688768983071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45a6355579efd88c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-505868668261388653225 : Int) * (493289162661527451312731712915836818385159340606492793915683020603177195629452083512661688768983071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-249539531783362416519591060074094468156676390331930541177885280035033663482510761377989765886240891903698021081514553975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH1) = N3.frac (-249539531783362416519591060074094468156676390331930541177885280035033663482510761377989765886240891903698021081514553975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-249539531783362416519591060074094468156676390331930541177885280035033663482510761377989765886240891903698021081514553975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789249625982444290215032395138013134442329438040319963850469048802633768394188437116966240057249276293177200156032498355593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH1)) = N3.frac (1789249625982444290215032395138013134442329438040319963850469048802633768394188437116966240057249276293177200156032498355593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789249625982444290215032395138013134442329438040319963850469048802633768394188437116966240057249276293177200156032498355593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789249625982444290215032395138013134442329438040319963850469048802633768394188437116966240057249276293177200156032498355593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P01AtanDown ^ 2)) * q11EdgeS005G037082P01AtanH1)) = q11EdgeS005G037082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P01AtanDown ^ 2) 0 5 q11EdgeS005G037082P01AtanH1 q11EdgeS005G037082P01AtanH0 q11EdgeS005G037082P01AtanH1_exact hBridge33
theorem q11EdgeS005G037082P01AtanP0_exact : (q11EdgeS005G037082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G037082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0828c8f15cd4ca73 : q11EdgeS005G037082P01AtanP1 = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanP1_exact : (q11EdgeS005G037082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G037082P01AtanP1 = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0828c8f15cd4ca73
  have hBridge2 : q11EdgeS005G037082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22491524365 : Int) * (22491524365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P01AtanDown ^ 2) = (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) := pow_two q11EdgeS005G037082P01AtanDown
  have hBridge10 : (q11EdgeS005G037082P01AtanDown ^ 2) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (505868668261388653225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P01AtanP0 * (q11EdgeS005G037082P01AtanDown ^ 2)) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (505868668261388653225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (505868668261388653225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P01AtanP0 * (q11EdgeS005G037082P01AtanDown ^ 2)) = q11EdgeS005G037082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P01AtanDown ^ 2) 0 q11EdgeS005G037082P01AtanP0 q11EdgeS005G037082P01AtanP1 q11EdgeS005G037082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d52d83c36e071e5e : q11EdgeS005G037082P01AtanP2 = N3.frac (255903109528550883742813336634779302900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanP2_exact : (q11EdgeS005G037082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G037082P01AtanP2 = N3.frac (255903109528550883742813336634779302900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d52d83c36e071e5e
  have hBridge2 : q11EdgeS005G037082P01AtanP1 = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0828c8f15cd4ca73
  have hBridge3 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22491524365 : Int) * (22491524365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P01AtanDown ^ 2) = (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) := pow_two q11EdgeS005G037082P01AtanDown
  have hBridge10 : (q11EdgeS005G037082P01AtanDown ^ 2) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (505868668261388653225 : Int) * (505868668261388653225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (255903109528550883742813336634779302900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P01AtanP1 * (q11EdgeS005G037082P01AtanDown ^ 2)) = N3.frac (255903109528550883742813336634779302900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255903109528550883742813336634779302900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (255903109528550883742813336634779302900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P01AtanP1 * (q11EdgeS005G037082P01AtanDown ^ 2)) = q11EdgeS005G037082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P01AtanDown ^ 2) 1 q11EdgeS005G037082P01AtanP1 q11EdgeS005G037082P01AtanP2 q11EdgeS005G037082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d741943ef847d7e6 : q11EdgeS005G037082P01AtanP3 = N3.frac (129453365221156312684957417363488933767841220797798704760765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanP3_exact : (q11EdgeS005G037082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G037082P01AtanP3 = N3.frac (129453365221156312684957417363488933767841220797798704760765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d741943ef847d7e6
  have hBridge2 : q11EdgeS005G037082P01AtanP2 = N3.frac (255903109528550883742813336634779302900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d52d83c36e071e5e
  have hBridge3 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22491524365 : Int) * (22491524365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P01AtanDown ^ 2) = (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) := pow_two q11EdgeS005G037082P01AtanDown
  have hBridge10 : (q11EdgeS005G037082P01AtanDown ^ 2) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255903109528550883742813336634779302900625 : Int) * (505868668261388653225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (129453365221156312684957417363488933767841220797798704760765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P01AtanP2 * (q11EdgeS005G037082P01AtanDown ^ 2)) = N3.frac (129453365221156312684957417363488933767841220797798704760765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129453365221156312684957417363488933767841220797798704760765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (129453365221156312684957417363488933767841220797798704760765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P01AtanP2 * (q11EdgeS005G037082P01AtanDown ^ 2)) = q11EdgeS005G037082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P01AtanDown ^ 2) 2 q11EdgeS005G037082P01AtanP2 q11EdgeS005G037082P01AtanP3 q11EdgeS005G037082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7858f815718b347e : q11EdgeS005G037082P01AtanP4 = N3.frac (65486401466381510108333015208316221798994662285243569629430228861003422538625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanP4_exact : (q11EdgeS005G037082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G037082P01AtanP4 = N3.frac (65486401466381510108333015208316221798994662285243569629430228861003422538625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7858f815718b347e
  have hBridge2 : q11EdgeS005G037082P01AtanP3 = N3.frac (129453365221156312684957417363488933767841220797798704760765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d741943ef847d7e6
  have hBridge3 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22491524365 : Int) * (22491524365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P01AtanDown ^ 2) = (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) := pow_two q11EdgeS005G037082P01AtanDown
  have hBridge10 : (q11EdgeS005G037082P01AtanDown ^ 2) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129453365221156312684957417363488933767841220797798704760765625 : Int) * (505868668261388653225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (65486401466381510108333015208316221798994662285243569629430228861003422538625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P01AtanP3 * (q11EdgeS005G037082P01AtanDown ^ 2)) = N3.frac (65486401466381510108333015208316221798994662285243569629430228861003422538625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65486401466381510108333015208316221798994662285243569629430228861003422538625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (65486401466381510108333015208316221798994662285243569629430228861003422538625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P01AtanP3 * (q11EdgeS005G037082P01AtanDown ^ 2)) = q11EdgeS005G037082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P01AtanDown ^ 2) 3 q11EdgeS005G037082P01AtanP3 q11EdgeS005G037082P01AtanP4 q11EdgeS005G037082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5492685f38ac21cf : q11EdgeS005G037082P01AtanP5 = N3.frac (33127518699029063582180086145113560339355213585305602057708640929379238349136815245935338898258291015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanP5_exact : (q11EdgeS005G037082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G037082P01AtanP5 = N3.frac (33127518699029063582180086145113560339355213585305602057708640929379238349136815245935338898258291015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5492685f38ac21cf
  have hBridge2 : q11EdgeS005G037082P01AtanP4 = N3.frac (65486401466381510108333015208316221798994662285243569629430228861003422538625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7858f815718b347e
  have hBridge3 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22491524365 : Int) * (22491524365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P01AtanDown ^ 2) = (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) := pow_two q11EdgeS005G037082P01AtanDown
  have hBridge10 : (q11EdgeS005G037082P01AtanDown ^ 2) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65486401466381510108333015208316221798994662285243569629430228861003422538625390625 : Int) * (505868668261388653225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (33127518699029063582180086145113560339355213585305602057708640929379238349136815245935338898258291015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P01AtanP4 * (q11EdgeS005G037082P01AtanDown ^ 2)) = N3.frac (33127518699029063582180086145113560339355213585305602057708640929379238349136815245935338898258291015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33127518699029063582180086145113560339355213585305602057708640929379238349136815245935338898258291015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (33127518699029063582180086145113560339355213585305602057708640929379238349136815245935338898258291015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P01AtanP4 * (q11EdgeS005G037082P01AtanDown ^ 2)) = q11EdgeS005G037082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P01AtanDown ^ 2) 4 q11EdgeS005G037082P01AtanP4 q11EdgeS005G037082P01AtanP5 q11EdgeS005G037082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ecb2e6f35767bf9a : q11EdgeS005G037082P01AtanP6 = N3.frac (16758173767082082785029959759232798304492965327042882529816384290947607752507911125580546780991194586080275924264336181640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanP6_exact : (q11EdgeS005G037082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G037082P01AtanP6 = N3.frac (16758173767082082785029959759232798304492965327042882529816384290947607752507911125580546780991194586080275924264336181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ecb2e6f35767bf9a
  have hBridge2 : q11EdgeS005G037082P01AtanP5 = N3.frac (33127518699029063582180086145113560339355213585305602057708640929379238349136815245935338898258291015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5492685f38ac21cf
  have hBridge3 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22491524365 : Int) * (22491524365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (505868668261388653225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P01AtanDown ^ 2) = (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanDown) := pow_two q11EdgeS005G037082P01AtanDown
  have hBridge10 : (q11EdgeS005G037082P01AtanDown ^ 2) = N3.frac (505868668261388653225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33127518699029063582180086145113560339355213585305602057708640929379238349136815245935338898258291015625 : Int) * (505868668261388653225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16758173767082082785029959759232798304492965327042882529816384290947607752507911125580546780991194586080275924264336181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P01AtanP5 * (q11EdgeS005G037082P01AtanDown ^ 2)) = N3.frac (16758173767082082785029959759232798304492965327042882529816384290947607752507911125580546780991194586080275924264336181640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16758173767082082785029959759232798304492965327042882529816384290947607752507911125580546780991194586080275924264336181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16758173767082082785029959759232798304492965327042882529816384290947607752507911125580546780991194586080275924264336181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P01AtanP5 * (q11EdgeS005G037082P01AtanDown ^ 2)) = q11EdgeS005G037082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P01AtanDown ^ 2) 5 q11EdgeS005G037082P01AtanP5 q11EdgeS005G037082P01AtanP6 q11EdgeS005G037082P01AtanP5_exact hBridge19
def q11EdgeS005G037082P01AtanSeries : QI := ⟨((632459661545233340803459703876325299148950956659230321191205194587885417589041773320181850120110815022960776333910659133719969225699093273517417175629249461535 : Rat) / (9009 * 2 ^ 520)), ((632459661573357173493778884675645098065039017386210580925720790712988821905852155807320005788798389183549417229664374436022948424858152784146996097399418438369 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G037082P01AtanShifted : QI := ⟨((3913787714101839298604668033626283397981914399675525728311473973808099139749244706642069895732923371581319050849707804928575828171828214522144163033832953907714342279829065899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3913787714115249787091989955413276644937003971163860637382869818622444710671164101989160003749851594969113917744655219034989403186173817778696864464945060336309636956073160533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G037082P01AtanPositive : QI := ⟨((19247585264345247142880978672452121811992428842768065920504912508050172443513537550619445943950035756517562908253197875375239812273558277628406907513669883807175282776072851627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19247585264358657631442025534205455914214890479203200431482107673346522941156594375804481225396488262567716225802555465861084232631166852584264704605336694000814169214948667221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G037082P01AtanValue : QI := ⟨((-1435263549515 : Rat) / 1099511627776), ((-1435263549513 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1ea2b538d5ba5012 : q11EdgeS005G037082P01AtanSeries.lo = N3.frac (632459661545233340803459703876325299148950956659230321191205194587885417589041773320181850120110815022960776333910659133719969225699093273517417175629249461535) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c46db02817428e75 : q11EdgeS005G037082P01AtanSeries.hi = N3.frac (632459661573357173493778884675645098065039017386210580925720790712988821905852155807320005788798389183549417229664374436022948424858152784146996097399418438369) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanSeries_exact : atser q11EdgeS005G037082P01AtanRatio = q11EdgeS005G037082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082P01AtanRatio q11EdgeS005G037082P01AtanDown q11EdgeS005G037082P01AtanUp q11EdgeS005G037082P01AtanH0 q11EdgeS005G037082P01AtanP6 q11EdgeS005G037082P01AtanSeries
    q11EdgeS005G037082P01AtanDown_exact q11EdgeS005G037082P01AtanUp_exact q11EdgeS005G037082P01AtanH0_exact q11EdgeS005G037082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P01AtanDown = N3.frac (22491524365) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P01AtanUp = N3.frac (11245762183) (549755813888) := by simp only [q11EdgeS005G037082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P01AtanH0 = N3.frac (1789249625982444290215032395138013134442329438040319963850469048802633768394188437116966240057249276293177200156032498355593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1186520c36588d10
  have hBridge7 : q11EdgeS005G037082P01AtanP6 = N3.frac (16758173767082082785029959759232798304492965327042882529816384290947607752507911125580546780991194586080275924264336181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ecb2e6f35767bf9a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22491524365 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G037082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (22491524365 : Int) * (1789249625982444290215032395138013134442329438040319963850469048802633768394188437116966240057249276293177200156032498355593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (40242951557851282815626532204510929950999673243040614319338743827822811478009656157817516543130061092626611880571886738496642393523445 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanH0) = N3.frac (40242951557851282815626532204510929950999673243040614319338743827822811478009656157817516543130061092626611880571886738496642393523445) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22491524365 : Int) * (16758173767082082785029959759232798304492965327042882529816384290947607752507911125580546780991194586080275924264336181640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (376916873595230499914448397179754016772634218624285185819198046256051368703994572936249442694685771883280615796514211929921182861328125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanP6) = N3.frac (376916873595230499914448397179754016772634218624285185819198046256051368703994572936249442694685771883280615796514211929921182861328125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (376916873595230499914448397179754016772634218624285185819198046256051368703994572936249442694685771883280615796514211929921182861328125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (376916873595230499914448397179754016772634218624285185819198046256051368703994572936249442694685771883280615796514211929921182861328125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanP6) / (13 : Rat)) = N3.frac (376916873595230499914448397179754016772634218624285185819198046256051368703994572936249442694685771883280615796514211929921182861328125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((40242951557851282815626532204510929950999673243040614319338743827822811478009656157817516543130061092626611880571886738496642393523445 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (376916873595230499914448397179754016772634218624285185819198046256051368703994572936249442694685771883280615796514211929921182861328125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (632459661545233340803459703876325299148950956659230321191205194587885417589041773320181850120110815022960776333910659133719969225699093273517417175629249461535 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanH0) - ((q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanP6) / (13 : Rat))) = N3.frac (632459661545233340803459703876325299148950956659230321191205194587885417589041773320181850120110815022960776333910659133719969225699093273517417175629249461535) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((40242951557851282815626532204510929950999673243040614319338743827822811478009656157817516543130061092626611880571886738496642393523445 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (376916873595230499914448397179754016772634218624285185819198046256051368703994572936249442694685771883280615796514211929921182861328125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (632459661545233340803982110663128288621832382137721460258452065614898676856587181812292737317134551501050418061485493613550196159193061971252287935075050242785 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanH0) + ((q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanP6) / (13 : Rat))) = N3.frac (632459661545233340803982110663128288621832382137721460258452065614898676856587181812292737317134551501050418061485493613550196159193061971252287935075050242785) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((11245762183 : Int) * 1099511627776 - (22491524365 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082P01AtanUp - q11EdgeS005G037082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((632459661545233340803982110663128288621832382137721460258452065614898676856587181812292737317134551501050418061485493613550196159193061971252287935075050242785 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (632459661573357173493778884675645098065039017386210580925720790712988821905852155807320005788798389183549417229664374436022948424858152784146996097399418438369 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanH0) + ((q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P01AtanUp - q11EdgeS005G037082P01AtanDown)) = N3.frac (632459661573357173493778884675645098065039017386210580925720790712988821905852155807320005788798389183549417229664374436022948424858152784146996097399418438369) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G037082P01AtanSeries.lo = N3.frac (632459661545233340803459703876325299148950956659230321191205194587885417589041773320181850120110815022960776333910659133719969225699093273517417175629249461535) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ea2b538d5ba5012
  have hBridge52 : q11EdgeS005G037082P01AtanSeries.hi = N3.frac (632459661573357173493778884675645098065039017386210580925720790712988821905852155807320005788798389183549417229664374436022948424858152784146996097399418438369) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c46db02817428e75
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (632459661545233340803459703876325299148950956659230321191205194587885417589041773320181850120110815022960776333910659133719969225699093273517417175629249461535 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (632459661545233340803459703876325299148950956659230321191205194587885417589041773320181850120110815022960776333910659133719969225699093273517417175629249461535 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanH0) - ((q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanP6) / (13 : Rat))) = q11EdgeS005G037082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (632459661573357173493778884675645098065039017386210580925720790712988821905852155807320005788798389183549417229664374436022948424858152784146996097399418438369 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (632459661573357173493778884675645098065039017386210580925720790712988821905852155807320005788798389183549417229664374436022948424858152784146996097399418438369 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanH0) + ((q11EdgeS005G037082P01AtanDown * q11EdgeS005G037082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P01AtanUp - q11EdgeS005G037082P01AtanDown)) = q11EdgeS005G037082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9e9a9c10d9c82837 : q11EdgeS005G037082P01AtanShifted.lo = N3.frac (3913787714101839298604668033626283397981914399675525728311473973808099139749244706642069895732923371581319050849707804928575828171828214522144163033832953907714342279829065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fde34609c0e388d3 : q11EdgeS005G037082P01AtanShifted.hi = N3.frac (3913787714115249787091989955413276644937003971163860637382869818622444710671164101989160003749851594969113917744655219034989403186173817778696864464945060336309636956073160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanShifted_exact : atanS q11EdgeS005G037082P01AtanReduced = q11EdgeS005G037082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082P01AtanReduced q11EdgeS005G037082P01AtanRatio q11EdgeS005G037082P01AtanIndex q11EdgeS005G037082P01AtanSeries q11EdgeS005G037082P01AtanShifted
    q11EdgeS005G037082P01AtanIndex_exact q11EdgeS005G037082P01AtanRatio_exact q11EdgeS005G037082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P01AtanSeries.lo = N3.frac (632459661545233340803459703876325299148950956659230321191205194587885417589041773320181850120110815022960776333910659133719969225699093273517417175629249461535) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ea2b538d5ba5012
  have hBridge9 : q11EdgeS005G037082P01AtanSeries.hi = N3.frac (632459661573357173493778884675645098065039017386210580925720790712988821905852155807320005788798389183549417229664374436022948424858152784146996097399418438369) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c46db02817428e75
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (632459661545233340803459703876325299148950956659230321191205194587885417589041773320181850120110815022960776333910659133719969225699093273517417175629249461535 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3913787714101839298604668033626283397981914399675525728311473973808099139749244706642069895732923371581319050849707804928575828171828214522144163033832953907714342279829065899 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G037082P01AtanSeries.lo) = N3.frac (3913787714101839298604668033626283397981914399675525728311473973808099139749244706642069895732923371581319050849707804928575828171828214522144163033832953907714342279829065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (632459661573357173493778884675645098065039017386210580925720790712988821905852155807320005788798389183549417229664374436022948424858152784146996097399418438369 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3913787714115249787091989955413276644937003971163860637382869818622444710671164101989160003749851594969113917744655219034989403186173817778696864464945060336309636956073160533 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G037082P01AtanSeries.hi) = N3.frac (3913787714115249787091989955413276644937003971163860637382869818622444710671164101989160003749851594969113917744655219034989403186173817778696864464945060336309636956073160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G037082P01AtanShifted.lo = N3.frac (3913787714101839298604668033626283397981914399675525728311473973808099139749244706642069895732923371581319050849707804928575828171828214522144163033832953907714342279829065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e9a9c10d9c82837
  have hBridge21 : q11EdgeS005G037082P01AtanShifted.hi = N3.frac (3913787714115249787091989955413276644937003971163860637382869818622444710671164101989160003749851594969113917744655219034989403186173817778696864464945060336309636956073160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fde34609c0e388d3
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3913787714101839298604668033626283397981914399675525728311473973808099139749244706642069895732923371581319050849707804928575828171828214522144163033832953907714342279829065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3913787714101839298604668033626283397981914399675525728311473973808099139749244706642069895732923371581319050849707804928575828171828214522144163033832953907714342279829065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G037082P01AtanSeries.lo) = q11EdgeS005G037082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3913787714115249787091989955413276644937003971163860637382869818622444710671164101989160003749851594969113917744655219034989403186173817778696864464945060336309636956073160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3913787714115249787091989955413276644937003971163860637382869818622444710671164101989160003749851594969113917744655219034989403186173817778696864464945060336309636956073160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G037082P01AtanSeries.hi) = q11EdgeS005G037082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G037082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_779c15cfa3cf9c0b : q11EdgeS005G037082P01AtanPositive.lo = N3.frac (19247585264345247142880978672452121811992428842768065920504912508050172443513537550619445943950035756517562908253197875375239812273558277628406907513669883807175282776072851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_baf9a826793a22a4 : q11EdgeS005G037082P01AtanPositive.hi = N3.frac (19247585264358657631442025534205455914214890479203200431482107673346522941156594375804481225396488262567716225802555465861084232631166852584264704605336694000814169214948667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P01AtanPositive_exact : atanP q11EdgeS005G037082P01AtanMagnitude = q11EdgeS005G037082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082P01AtanMagnitude q11EdgeS005G037082P01AtanReduced q11EdgeS005G037082P01AtanShifted q11EdgeS005G037082P01AtanPositive
    q11EdgeS005G037082P01AtanReduced_exact q11EdgeS005G037082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P01AtanMagnitude = N3.frac (214243135884101946113) (58241169106875000000) := by simp only [q11EdgeS005G037082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (58241169106875000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 58241169106875000000 < (214243135884101946113 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082P01AtanShifted.lo = N3.frac (3913787714101839298604668033626283397981914399675525728311473973808099139749244706642069895732923371581319050849707804928575828171828214522144163033832953907714342279829065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e9a9c10d9c82837
  have hBridge24 : q11EdgeS005G037082P01AtanShifted.hi = N3.frac (3913787714115249787091989955413276644937003971163860637382869818622444710671164101989160003749851594969113917744655219034989403186173817778696864464945060336309636956073160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fde34609c0e388d3
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3913787714115249787091989955413276644937003971163860637382869818622444710671164101989160003749851594969113917744655219034989403186173817778696864464945060336309636956073160533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19247585264345247142880978672452121811992428842768065920504912508050172443513537550619445943950035756517562908253197875375239812273558277628406907513669883807175282776072851627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P01AtanShifted.hi) = N3.frac (19247585264345247142880978672452121811992428842768065920504912508050172443513537550619445943950035756517562908253197875375239812273558277628406907513669883807175282776072851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3913787714101839298604668033626283397981914399675525728311473973808099139749244706642069895732923371581319050849707804928575828171828214522144163033832953907714342279829065899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19247585264358657631442025534205455914214890479203200431482107673346522941156594375804481225396488262567716225802555465861084232631166852584264704605336694000814169214948667221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P01AtanShifted.lo) = N3.frac (19247585264358657631442025534205455914214890479203200431482107673346522941156594375804481225396488262567716225802555465861084232631166852584264704605336694000814169214948667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082P01AtanPositive.lo = N3.frac (19247585264345247142880978672452121811992428842768065920504912508050172443513537550619445943950035756517562908253197875375239812273558277628406907513669883807175282776072851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_779c15cfa3cf9c0b
  have hBridge46 : q11EdgeS005G037082P01AtanPositive.hi = N3.frac (19247585264358657631442025534205455914214890479203200431482107673346522941156594375804481225396488262567716225802555465861084232631166852584264704605336694000814169214948667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_baf9a826793a22a4
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19247585264345247142880978672452121811992428842768065920504912508050172443513537550619445943950035756517562908253197875375239812273558277628406907513669883807175282776072851627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19247585264345247142880978672452121811992428842768065920504912508050172443513537550619445943950035756517562908253197875375239812273558277628406907513669883807175282776072851627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P01AtanShifted.hi) = q11EdgeS005G037082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19247585264358657631442025534205455914214890479203200431482107673346522941156594375804481225396488262567716225802555465861084232631166852584264704605336694000814169214948667221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19247585264358657631442025534205455914214890479203200431482107673346522941156594375804481225396488262567716225802555465861084232631166852584264704605336694000814169214948667221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P01AtanShifted.lo) = q11EdgeS005G037082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082P01AtanValue_exact : atanI q11EdgeS005G037082P01AtanArgument = q11EdgeS005G037082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082P01AtanArgument q11EdgeS005G037082P01AtanMagnitude q11EdgeS005G037082P01AtanPositive q11EdgeS005G037082P01AtanValue
    q11EdgeS005G037082P01AtanMagnitude_exact q11EdgeS005G037082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P01AtanArgument = N3.frac (-214243135884101946113) (58241169106875000000) := by simp only [q11EdgeS005G037082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (58241169106875000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-214243135884101946113 : Int) * 1 < (0 : Int) * 58241169106875000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G037082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P01AtanPositive.lo = N3.frac (19247585264345247142880978672452121811992428842768065920504912508050172443513537550619445943950035756517562908253197875375239812273558277628406907513669883807175282776072851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_779c15cfa3cf9c0b
  have hBridge10 : q11EdgeS005G037082P01AtanPositive.hi = N3.frac (19247585264358657631442025534205455914214890479203200431482107673346522941156594375804481225396488262567716225802555465861084232631166852584264704605336694000814169214948667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_baf9a826793a22a4
  have hBridge11 : (-q11EdgeS005G037082P01AtanPositive.hi) = N3.frac (-19247585264358657631442025534205455914214890479203200431482107673346522941156594375804481225396488262567716225802555465861084232631166852584264704605336694000814169214948667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (19247585264358657631442025534205455914214890479203200431482107673346522941156594375804481225396488262567716225802555465861084232631166852584264704605336694000814169214948667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1435263549515 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-19247585264358657631442025534205455914214890479203200431482107673346522941156594375804481225396488262567716225802555465861084232631166852584264704605336694000814169214948667221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1793182456756687050944455082677827809210780011757861326156641743443380114801011850020907245917547710709338392877849226331418413980500823206280479147065817186682871556555669504 rfl
  have hInt14 : (-19247585264358657631442025534205455914214890479203200431482107673346522941156594375804481225396488262567716225802555465861084232631166852584264704605336694000814169214948667221 : Int) * 1099511627776 < ((-1435263549515 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12951805536511484002529957906682092571949084084643124018070844224145654571103844682450782884964487565176830675774745113529600718130439929802437873379278374813317128443444330495 rfl
  have hBridge15 : (rdn (-q11EdgeS005G037082P01AtanPositive.hi)) = N3.frac (-1435263549515) 1099511627776 := root129_rdn_cert (-1435263549515 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G037082P01AtanPositive.lo) = N3.frac (-19247585264345247142880978672452121811992428842768065920504912508050172443513537550619445943950035756517562908253197875375239812273558277628406907513669883807175282776072851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (19247585264345247142880978672452121811992428842768065920504912508050172443513537550619445943950035756517562908253197875375239812273558277628406907513669883807175282776072851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1435263549513 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-19247585264345247142880978672452121811992428842768065920504912508050172443513537550619445943950035756517562908253197875375239812273558277628406907513669883807175282776072851627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1793182570516578910494858223108280574558371917406472591756876871599406712560970016728503822914074907883960862417264199751795558240473896837655287662243414327042802835100008447 rfl
  have hInt19 : (-19247585264345247142880978672452121811992428842768065920504912508050172443513537550619445943950035756517562908253197875375239812273558277628406907513669883807175282776072851627 : Int) * 1099511627776 ≤ (-1435263549513 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12951805422751592142979554766251639806601492178994512752470609095989627973343886515743186307967960368002208206235330140109223573870466856171063064864100777672957197164899991552 rfl
  have hBridge20 : (rup (-q11EdgeS005G037082P01AtanPositive.lo)) = N3.frac (-1435263549513) 1099511627776 := root129_rup_cert (-1435263549513 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082P01AtanValue.lo = N3.frac (-1435263549515) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G037082P01AtanValue.hi = N3.frac (-1435263549513) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1435263549515 : Int) * 1099511627776 = (-1435263549515 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G037082P01AtanPositive.hi)) = q11EdgeS005G037082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1435263549513 : Int) * 1099511627776 = (-1435263549513 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G037082P01AtanPositive.lo)) = q11EdgeS005G037082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G037082P01 : EV := ⟨⟨((721056213999 : Rat) / 1099511627776), ((721056214001 : Rat) / 1099511627776)⟩, ⟨((-1378350915337 : Rat) / 2199023255552), ((-1378350915335 : Rat) / 2199023255552)⟩, ⟨((-1435263549515 : Rat) / 1099511627776), ((-1435263549513 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G037082P01AtU_exact : edge q11EdgeS005G037082P01U q11EdgeS005G037082Y = q11EdgeS005G037082P01 := by
  refine q11Edge082_exact q11EdgeS005G037082P01U q11EdgeS005G037082Y q11EdgeS005G037082P01LogArgument q11EdgeS005G037082P01AtanArgument q11EdgeS005G037082P01LogValue q11EdgeS005G037082P01AtanValue q11EdgeS005G037082P01
    q11EdgeS005G037082P01LogArgument_exact q11EdgeS005G037082P01AtanArgument_exact q11EdgeS005G037082P01LogValue_exact q11EdgeS005G037082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P01U = N3.frac (-214243135884101946113) (415532793952974002500) := by simp only [q11EdgeS005G037082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (415532793952974002500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-214243135884101946113 : Int) * 1 < (0 : Int) * 415532793952974002500 := by decide +kernel
  have hBridge19 : q11EdgeS005G037082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082P01LogValue.lo = N3.frac (-1378350915337) (1099511627776) := by simp only [q11EdgeS005G037082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082P01LogValue.hi = N3.frac (-1378350915335) (1099511627776) := by simp only [q11EdgeS005G037082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1378350915337 : Int) * (2199023255552 : Int) = (-1378350915337 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.lo) = N3.frac (-1378350915337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1378350915335 : Int) * (2199023255552 : Int) = (-1378350915335 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.hi) = N3.frac (-1378350915335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082P01AtanValue.lo = N3.frac (-1435263549515) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082P01AtanValue.hi = N3.frac (-1435263549513) (1099511627776) := by simp only [q11EdgeS005G037082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1378350915335 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3577374170887 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.hi) - (1 : Rat)) = N3.frac (-3577374170887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-214243135884101946113 : Int) * (-3577374170887 : Int) * (913766277347087310169969786880000 : Int) = (766427860601620077200576527412231 : Int) * 415532793952974002500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.hi) - (1 : Rat))) = N3.frac (766427860601620077200576527412231) (913766277347087310169969786880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (393864774718572116452573184 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (-1435263549515 : Int) * (393864774718572116452573184 : Int) = (-72061575086411012835703125 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082P01AtanValue.lo) = N3.frac (-72061575086411012835703125) (393864774718572116452573184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (393864774718572116452573184 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (70289713642083639243843829760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((766427860601620077200576527412231 : Int) * 393864774718572116452573184 + (-72061575086411012835703125 : Int) * 913766277347087310169969786880000) * (70289713642083639243843829760000 : Int) = (46095769723165117493980405954787 : Int) * 913766277347087310169969786880000 * 393864774718572116452573184 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P01AtanValue.lo)) = N3.frac (46095769723165117493980405954787) (70289713642083639243843829760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1378350915337 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3577374170889 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.lo) - (1 : Rat)) = N3.frac (-3577374170889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (415532793952974002500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-214243135884101946113 : Int) * (-3577374170889 : Int) * (913766277347087310169969786880000 : Int) = (766427860602048563472344731304457 : Int) * 415532793952974002500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.lo) - (1 : Rat))) = N3.frac (766427860602048563472344731304457) (913766277347087310169969786880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (-1435263549513 : Int) * (11422078466838591377124622336 : Int) = (-2089785677503007313780046875 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082P01AtanValue.hi) = N3.frac (-2089785677503007313780046875) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (913766277347087310169969786880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (70289713642083639243843829760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((766427860602048563472344731304457 : Int) * 11422078466838591377124622336 + (-2089785677503007313780046875 : Int) * 913766277347087310169969786880000) * (70289713642083639243843829760000 : Int) = (46095769723215998336149306254189 : Int) * 913766277347087310169969786880000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P01AtanValue.hi)) = N3.frac (46095769723215998336149306254189) (70289713642083639243843829760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (70289713642083639243843829760000 : Nat) := by decide +kernel
  have hInt79 : (721056213999 : Int) * 70289713642083639243843829760000 ≤ (46095769723165117493980405954787 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (46095769723165117493980405954787 : Int) * 1099511627776 < ((721056213999 : Int)+1) * 70289713642083639243843829760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P01AtanValue.lo))) = N3.frac (721056213999) 1099511627776 := root129_rdn_cert (721056213999 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (70289713642083639243843829760000 : Nat) := by decide +kernel
  have hInt83 : ((721056214001 : Int)-1) * 70289713642083639243843829760000 < (46095769723215998336149306254189 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (46095769723215998336149306254189 : Int) * 1099511627776 ≤ (721056214001 : Int) * 70289713642083639243843829760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P01AtanValue.hi))) = N3.frac (721056214001) 1099511627776 := root129_rup_cert (721056214001 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082P01.g.lo = N3.frac (721056213999) (1099511627776) := by simp only [q11EdgeS005G037082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (721056213999 : Int) * 1099511627776 = (721056213999 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P01AtanValue.lo))) = q11EdgeS005G037082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082P01.g.hi = N3.frac (721056214001) (1099511627776) := by simp only [q11EdgeS005G037082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (721056214001 : Int) * 1099511627776 = (721056214001 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P01AtanValue.hi))) = q11EdgeS005G037082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082P01.l.lo = N3.frac (-1378350915337) (2199023255552) := by simp only [q11EdgeS005G037082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1378350915337 : Int) * 2199023255552 = (-1378350915337 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.lo) = q11EdgeS005G037082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082P01.l.hi = N3.frac (-1378350915335) (2199023255552) := by simp only [q11EdgeS005G037082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1378350915335 : Int) * 2199023255552 = (-1378350915335 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P01LogValue.hi) = q11EdgeS005G037082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082P01.a.lo = N3.frac (-1435263549515) (1099511627776) := by simp only [q11EdgeS005G037082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1435263549515 : Int) * 1099511627776 = (-1435263549515 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082P01AtanValue.lo = q11EdgeS005G037082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082P01.a.hi = N3.frac (-1435263549513) (1099511627776) := by simp only [q11EdgeS005G037082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1435263549513 : Int) * 1099511627776 = (-1435263549513 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082P01AtanValue.hi = q11EdgeS005G037082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082P01_exact : edge (q11EdgeS005G037082X - pinnedEdge 1) q11EdgeS005G037082Y = q11EdgeS005G037082P01 := by
  rw [q11EdgeS005G037082P01U_exact]
  exact q11EdgeS005G037082P01AtU_exact

end Li2Lean.P0.Q11Data
end
