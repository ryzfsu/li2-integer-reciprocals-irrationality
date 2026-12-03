/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G032.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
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
def q11EdgeS003G032082P03U : Rat := ((546792581925518742639 : Rat) / 325264342201343211250)
def q11EdgeS003G032082P03LogArgument : Rat := ((319900092316920105370781127994075516684321 : Rat) / 105796892307672498287335583716462126562500)
def q11EdgeS003G032082P03AtanArgument : Rat := ((546792581925518742639 : Rat) / 144630441706250000000)
theorem q11EdgeS003G032082P03U_exact : q11EdgeS003G032082X - pinnedEdge 3 = q11EdgeS003G032082P03U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (325264342201343211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 32 - (20 : Int) * 1301057368805372845000) * (325264342201343211250 : Int) = (546792581925518742639 : Int) * 1301057368805372845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G032082X - pinnedEdge 3) = N3.frac (546792581925518742639) (325264342201343211250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082P03U = N3.frac (546792581925518742639) (325264342201343211250) := rfl
  have hInt9 : (325264342201343211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (325264342201343211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (546792581925518742639 : Int) * 325264342201343211250 = (546792581925518742639 : Int) * 325264342201343211250 := rfl
  have hBridge12 : (q11EdgeS003G032082X - pinnedEdge 3) = q11EdgeS003G032082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082P03LogArgument_exact : q11EdgeS003G032082P03U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082P03LogArgument := by
  have hBridge1 : q11EdgeS003G032082P03U = N3.frac (546792581925518742639) (325264342201343211250) := rfl
  have hInt2 : (325264342201343211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (325264342201343211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (105796892307672498287335583716462126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546792581925518742639 : Int) * (546792581925518742639 : Int) * (105796892307672498287335583716462126562500 : Int) = (298982127648775125959492065494075516684321 : Int) * 325264342201343211250 * 325264342201343211250 := rfl
  have hBridge6 : (q11EdgeS003G032082P03U * q11EdgeS003G032082P03U) = N3.frac (298982127648775125959492065494075516684321) (105796892307672498287335583716462126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03U ^ 2) = (q11EdgeS003G032082P03U * q11EdgeS003G032082P03U) := pow_two q11EdgeS003G032082P03U
  have hBridge8 : (q11EdgeS003G032082P03U ^ 2) = N3.frac (298982127648775125959492065494075516684321) (105796892307672498287335583716462126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt10 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115704353365000000 : Int) * (115704353365000000 : Int) * (67710011076910398903894773578535761 : Int) = (13387497387612786823225000000000000 : Int) * 260211473761074569 * 260211473761074569 := rfl
  have hBridge14 : (q11EdgeS003G032082Y * q11EdgeS003G032082Y) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G032082Y ^ 2) = (q11EdgeS003G032082Y * q11EdgeS003G032082Y) := pow_two q11EdgeS003G032082Y
  have hBridge16 : (q11EdgeS003G032082Y ^ 2) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := hBridge15.trans hBridge14
  have hInt17 : (105796892307672498287335583716462126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105796892307672498287335583716462126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((298982127648775125959492065494075516684321 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 105796892307672498287335583716462126562500) * (105796892307672498287335583716462126562500 : Int) = (319900092316920105370781127994075516684321 : Int) * 105796892307672498287335583716462126562500 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082P03U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (319900092316920105370781127994075516684321) (105796892307672498287335583716462126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082P03LogArgument = N3.frac (319900092316920105370781127994075516684321) (105796892307672498287335583716462126562500) := rfl
  have hInt23 : (105796892307672498287335583716462126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (105796892307672498287335583716462126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (319900092316920105370781127994075516684321 : Int) * 105796892307672498287335583716462126562500 = (319900092316920105370781127994075516684321 : Int) * 105796892307672498287335583716462126562500 := rfl
  have hBridge26 : ((q11EdgeS003G032082P03U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082P03AtanArgument_exact : q11EdgeS003G032082P03U / q11EdgeS003G032082Y = q11EdgeS003G032082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G032082P03U = N3.frac (546792581925518742639) (325264342201343211250) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (325264342201343211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144630441706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (546792581925518742639 : Int) * 260211473761074569 * (144630441706250000000 : Int) = (546792581925518742639 : Int) * 325264342201343211250 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082P03U / q11EdgeS003G032082Y) = N3.frac (546792581925518742639) (144630441706250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082P03AtanArgument = N3.frac (546792581925518742639) (144630441706250000000) := rfl
  have hInt10 : (144630441706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144630441706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (546792581925518742639 : Int) * 144630441706250000000 = (546792581925518742639 : Int) * 144630441706250000000 := rfl
  have hBridge13 : (q11EdgeS003G032082P03U / q11EdgeS003G032082Y) = q11EdgeS003G032082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082P03LogK : Int := 2
def q11EdgeS003G032082P03LogDown : Rat := ((831153599025 : Rat) / 1099511627776)
def q11EdgeS003G032082P03LogUp : Rat := ((415576799513 : Rat) / 549755813888)
def q11EdgeS003G032082P03LogY : Rat := ((-268358028751 : Rat) / 1930665226801)
theorem q11EdgeS003G032082P03LogK_exact : logRed q11EdgeS003G032082P03LogArgument = q11EdgeS003G032082P03LogK := by
  have hBridge1 : q11EdgeS003G032082P03LogArgument = N3.frac (319900092316920105370781127994075516684321) (105796892307672498287335583716462126562500) := rfl
  have hInt2 : (105796892307672498287335583716462126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-36254878358280962171534730867327508017419 : Int) * 319900092316920105370781127994075516684321 + (109624571013147749111014869092144501590923 : Int) * 105796892307672498287335583716462126562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082P03LogArgument.num = (319900092316920105370781127994075516684321 : Int) ∧ q11EdgeS003G032082P03LogArgument.den = (105796892307672498287335583716462126562500 : Nat) := N3.canonical hInt2 (-36254878358280962171534730867327508017419) (109624571013147749111014869092144501590923) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 319900092316920105370781127994075516684321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (319900092316920105370781127994075516684321 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 319900092316920105370781127994075516684321 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 105796892307672498287335583716462126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (105796892307672498287335583716462126562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 105796892307672498287335583716462126562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (105796892307672498287335583716462126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (211593784615344996574671167432924253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (319900092316920105370781127994075516684321 : Int) * 1 * (211593784615344996574671167432924253125000 : Int) = (319900092316920105370781127994075516684321 : Int) * 105796892307672498287335583716462126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082P03LogArgument / pow2z (1 : Int)) = N3.frac (319900092316920105370781127994075516684321) (211593784615344996574671167432924253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (211593784615344996574671167432924253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211593784615344996574671167432924253124999 rfl
  have hInt41 : (4 : Int) * 211593784615344996574671167432924253125000 < (319900092316920105370781127994075516684321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113325138489380329813658714250529537552962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G032082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G032082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 319900092316920105370781127994075516684321 : Int) - (Nat.log2 105796892307672498287335583716462126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G032082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G032082P03LogDown_exact : rdn (q11EdgeS003G032082P03LogArgument / pow2z q11EdgeS003G032082P03LogK) = q11EdgeS003G032082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G032082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P03LogArgument = N3.frac (319900092316920105370781127994075516684321) (105796892307672498287335583716462126562500) := rfl
  have hInt10 : (105796892307672498287335583716462126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (319900092316920105370781127994075516684321 : Int) * 1 * (423187569230689993149342334865848506250000 : Int) = (319900092316920105370781127994075516684321 : Int) * 105796892307672498287335583716462126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P03LogArgument / pow2z q11EdgeS003G032082P03LogK) = N3.frac (319900092316920105370781127994075516684321) (423187569230689993149342334865848506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (423187569230689993149342334865848506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (831153599025 : Int) * 423187569230689993149342334865848506250000 ≤ (319900092316920105370781127994075516684321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340158033040522133840646503738322641050096 rfl
  have hInt18 : (319900092316920105370781127994075516684321 : Int) * 1099511627776 < ((831153599025 : Int)+1) * 423187569230689993149342334865848506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83029536190167859308695831127525865199903 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082P03LogArgument / pow2z q11EdgeS003G032082P03LogK)) = N3.frac (831153599025) 1099511627776 := root129_rdn_cert (831153599025 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P03LogDown = N3.frac (831153599025) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (831153599025 : Int) * 1099511627776 = (831153599025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082P03LogArgument / pow2z q11EdgeS003G032082P03LogK)) = q11EdgeS003G032082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P03LogUp_exact : rup (q11EdgeS003G032082P03LogArgument / pow2z q11EdgeS003G032082P03LogK) = q11EdgeS003G032082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G032082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P03LogArgument = N3.frac (319900092316920105370781127994075516684321) (105796892307672498287335583716462126562500) := rfl
  have hInt10 : (105796892307672498287335583716462126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (319900092316920105370781127994075516684321 : Int) * 1 * (423187569230689993149342334865848506250000 : Int) = (319900092316920105370781127994075516684321 : Int) * 105796892307672498287335583716462126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P03LogArgument / pow2z q11EdgeS003G032082P03LogK) = N3.frac (319900092316920105370781127994075516684321) (423187569230689993149342334865848506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (423187569230689993149342334865848506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((831153599026 : Int)-1) * 423187569230689993149342334865848506250000 < (319900092316920105370781127994075516684321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340158033040522133840646503738322641050095 rfl
  have hInt18 : (319900092316920105370781127994075516684321 : Int) * 1099511627776 ≤ (831153599026 : Int) * 423187569230689993149342334865848506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83029536190167859308695831127525865199904 rfl
  have hBridge19 : (rup (q11EdgeS003G032082P03LogArgument / pow2z q11EdgeS003G032082P03LogK)) = N3.frac (831153599026) 1099511627776 := root129_rup_cert (831153599026 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P03LogUp = N3.frac (415576799513) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (831153599026 : Int) * 549755813888 = (415576799513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082P03LogArgument / pow2z q11EdgeS003G032082P03LogK)) = q11EdgeS003G032082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P03LogY_exact : logCoordinate q11EdgeS003G032082P03LogDown = q11EdgeS003G032082P03LogY := by
  have hBridge1 : q11EdgeS003G032082P03LogDown = N3.frac (831153599025) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((831153599025 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-268358028751 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082P03LogDown - (1 : Rat)) = N3.frac (-268358028751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((831153599025 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1930665226801 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082P03LogDown + (1 : Rat)) = N3.frac (1930665226801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-268358028751 : Int) * 1099511627776 * (1930665226801 : Int) = (-268358028751 : Int) * 1099511627776 * (1930665226801 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082P03LogDown - (1 : Rat)) / (q11EdgeS003G032082P03LogDown + (1 : Rat))) = N3.frac (-268358028751) (1930665226801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082P03LogDown = ((q11EdgeS003G032082P03LogDown - (1 : Rat)) / (q11EdgeS003G032082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082P03LogDown = N3.frac (-268358028751) (1930665226801) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt23 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-268358028751 : Int) * 1930665226801 = (-268358028751 : Int) * 1930665226801 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082P03LogDown = q11EdgeS003G032082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082P03LogH0 : Rat := ((2509536928115367196287079144733762645991844402662060074732947385589768472454354842560869061959507580274352961217875354950012908 : Rat) / 2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465)
def q11EdgeS003G032082P03LogH1 : Rat := ((225586436082621322829736109210401779393096541150206806850179348102521655725465600955468461195308729443 : Rat) / 668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465)
def q11EdgeS003G032082P03LogH2 : Rat := ((36392987687927744381191542421431650579699055119777517600534531747337576936288 : Rat) / 179450670932102321774809600596254840502387158160798132347966477402150189175465)
def q11EdgeS003G032082P03LogH3 : Rat := ((1396504334852399665134435037228865056056797021640239 : Rat) / 9628555386015884655156765348790622741003803314610293)
def q11EdgeS003G032082P03LogH4 : Rat := ((41650294682120227339209620 : Rat) / 369019353579877120100666499)
def q11EdgeS003G032082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P03LogP1 : Rat := ((72016031595122542620001 : Rat) / 3727468217978556768693601)
def q11EdgeS003G032082P03LogP2 : Rat := ((5186308806709688310412467206556906709485240001 : Rat) / 13894019316040237597628810027114895730164218347201)
def q11EdgeS003G032082P03LogP3 : Rat := ((373497378886067205224574870923051611456222507092656288662760827860001 : Rat) / 51789515420520150584360635092714239683228617073823414819037944416204960801)
def q11EdgeS003G032082P03LogP4 : Rat := ((26897799038554471104118537829040714824721281167868837449746382985973491917299591276570480001 : Rat) / 193043772754499231773369863693920628070771765680479550095768054567478681242643072369017428184534401)
def q11EdgeS003G032082P03LogP5 : Rat := ((1937072745399795540929159998622250360245756551473243923875746770293451344692798853787166759728209022420256713100001 : Rat) / 719564527621070720669217293433636501196644405116390436140893486283753640538200511972504168540526266168785965233597213068001)
def q11EdgeS003G032082P03LogP6 : Rat := ((139500292034762440551448323083385314709629831885014459321037496190554687268604011266707858892141243707349063206895267618249877701255720001 : Rat) / 2682153907492294469819204800580645201620591228162897728860420049154293784032027339123830348497518330936017566729013087654436155329835683361946561601)
theorem q11EdgeS003G032082P03LogH6_exact : hsum (q11EdgeS003G032082P03LogY ^ 2) 6 0 = q11EdgeS003G032082P03LogH6 := by
  have hBridge1 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt2 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge6 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge8 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082P03LogH5_exact : hsum (q11EdgeS003G032082P03LogY ^ 2) 5 1 = q11EdgeS003G032082P03LogH5 := by
  have hBridge1 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt2 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge6 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge8 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72016031595122542620001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3727468217978556768693601 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH6)) = q11EdgeS003G032082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P03LogY ^ 2) 5 0 q11EdgeS003G032082P03LogH6 q11EdgeS003G032082P03LogH5 q11EdgeS003G032082P03LogH6_exact hBridge32
theorem q11EdgeS003G032082P03LogH4_exact : hsum (q11EdgeS003G032082P03LogY ^ 2) 4 2 = q11EdgeS003G032082P03LogH4 := by
  have hBridge1 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt2 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge6 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge8 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P03LogH4 = N3.frac (41650294682120227339209620) (369019353579877120100666499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41002150397764124455629611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72016031595122542620001 : Int) * (1 : Int) * (41002150397764124455629611 : Int) = (72016031595122542620001 : Int) * 3727468217978556768693601 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH5) = N3.frac (72016031595122542620001) (41002150397764124455629611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41002150397764124455629611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (369019353579877120100666499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41002150397764124455629611 + (72016031595122542620001 : Int) * 9) * (369019353579877120100666499 : Int) = (41650294682120227339209620 : Int) * 9 * 41002150397764124455629611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH5)) = N3.frac (41650294682120227339209620) (369019353579877120100666499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (369019353579877120100666499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (369019353579877120100666499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41650294682120227339209620 : Int) * 369019353579877120100666499 = (41650294682120227339209620 : Int) * 369019353579877120100666499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH5)) = q11EdgeS003G032082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P03LogY ^ 2) 4 1 q11EdgeS003G032082P03LogH5 q11EdgeS003G032082P03LogH4 q11EdgeS003G032082P03LogH5_exact hBridge32
theorem q11EdgeS003G032082P03LogH3_exact : hsum (q11EdgeS003G032082P03LogY ^ 2) 3 3 = q11EdgeS003G032082P03LogH3 := by
  have hBridge1 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt2 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge6 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge8 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P03LogH3 = N3.frac (1396504334852399665134435037228865056056797021640239) (9628555386015884655156765348790622741003803314610293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P03LogH4 = N3.frac (41650294682120227339209620) (369019353579877120100666499) := rfl
  have hInt19 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (369019353579877120100666499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1375507912287983522165252192684374677286257616372899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72016031595122542620001 : Int) * (41650294682120227339209620 : Int) * (1375507912287983522165252192684374677286257616372899 : Int) = (2999488937773734709883263506355768395791343609620 : Int) * 3727468217978556768693601 * 369019353579877120100666499 := rfl
  have hBridge23 : ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH4) = N3.frac (2999488937773734709883263506355768395791343609620) (1375507912287983522165252192684374677286257616372899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1375507912287983522165252192684374677286257616372899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9628555386015884655156765348790622741003803314610293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1375507912287983522165252192684374677286257616372899 + (2999488937773734709883263506355768395791343609620 : Int) * 7) * (9628555386015884655156765348790622741003803314610293 : Int) = (1396504334852399665134435037228865056056797021640239 : Int) * 7 * 1375507912287983522165252192684374677286257616372899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH4)) = N3.frac (1396504334852399665134435037228865056056797021640239) (9628555386015884655156765348790622741003803314610293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9628555386015884655156765348790622741003803314610293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9628555386015884655156765348790622741003803314610293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1396504334852399665134435037228865056056797021640239 : Int) * 9628555386015884655156765348790622741003803314610293 = (1396504334852399665134435037228865056056797021640239 : Int) * 9628555386015884655156765348790622741003803314610293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH4)) = q11EdgeS003G032082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P03LogY ^ 2) 3 2 q11EdgeS003G032082P03LogH4 q11EdgeS003G032082P03LogH3 q11EdgeS003G032082P03LogH4_exact hBridge32
theorem q11EdgeS003G032082P03LogH2_exact : hsum (q11EdgeS003G032082P03LogY ^ 2) 2 4 = q11EdgeS003G032082P03LogH2 := by
  have hBridge1 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt2 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge6 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge8 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P03LogH2 = N3.frac (36392987687927744381191542421431650579699055119777517600534531747337576936288) (179450670932102321774809600596254840502387158160798132347966477402150189175465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P03LogH3 = N3.frac (1396504334852399665134435037228865056056797021640239) (9628555386015884655156765348790622741003803314610293) := rfl
  have hInt19 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9628555386015884655156765348790622741003803314610293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35890134186420464354961920119250968100477431632159626469593295480430037835093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72016031595122542620001 : Int) * (1396504334852399665134435037228865056056797021640239 : Int) * (35890134186420464354961920119250968100477431632159626469593295480430037835093 : Int) = (100570700301456005245924460436136495844324697523578226188247253381507820239 : Int) * 3727468217978556768693601 * 9628555386015884655156765348790622741003803314610293 := rfl
  have hBridge23 : ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH3) = N3.frac (100570700301456005245924460436136495844324697523578226188247253381507820239) (35890134186420464354961920119250968100477431632159626469593295480430037835093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35890134186420464354961920119250968100477431632159626469593295480430037835093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (179450670932102321774809600596254840502387158160798132347966477402150189175465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35890134186420464354961920119250968100477431632159626469593295480430037835093 + (100570700301456005245924460436136495844324697523578226188247253381507820239 : Int) * 5) * (179450670932102321774809600596254840502387158160798132347966477402150189175465 : Int) = (36392987687927744381191542421431650579699055119777517600534531747337576936288 : Int) * 5 * 35890134186420464354961920119250968100477431632159626469593295480430037835093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH3)) = N3.frac (36392987687927744381191542421431650579699055119777517600534531747337576936288) (179450670932102321774809600596254840502387158160798132347966477402150189175465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179450670932102321774809600596254840502387158160798132347966477402150189175465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179450670932102321774809600596254840502387158160798132347966477402150189175465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36392987687927744381191542421431650579699055119777517600534531747337576936288 : Int) * 179450670932102321774809600596254840502387158160798132347966477402150189175465 = (36392987687927744381191542421431650579699055119777517600534531747337576936288 : Int) * 179450670932102321774809600596254840502387158160798132347966477402150189175465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH3)) = q11EdgeS003G032082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P03LogY ^ 2) 2 3 q11EdgeS003G032082P03LogH3 q11EdgeS003G032082P03LogH2 q11EdgeS003G032082P03LogH3_exact hBridge32
theorem q11EdgeS003G032082P03LogH1_exact : hsum (q11EdgeS003G032082P03LogY ^ 2) 1 5 = q11EdgeS003G032082P03LogH1 := by
  have hBridge1 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt2 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge6 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge8 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P03LogH1 = N3.frac (225586436082621322829736109210401779393096541150206806850179348102521655725465600955468461195308729443) (668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P03LogH2 = N3.frac (36392987687927744381191542421431650579699055119777517600534531747337576936288) (179450670932102321774809600596254840502387158160798132347966477402150189175465) := rfl
  have hInt19 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179450670932102321774809600596254840502387158160798132347966477402150189175465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72016031595122542620001 : Int) * (36392987687927744381191542421431650579699055119777517600534531747337576936288 : Int) * (668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465 : Int) = (2620878551174710131493916643923453971355151789252926489567245077083778890212852369253331642171496288 : Int) * 3727468217978556768693601 * 179450670932102321774809600596254840502387158160798132347966477402150189175465 := rfl
  have hBridge23 : ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH2) = N3.frac (2620878551174710131493916643923453971355151789252926489567245077083778890212852369253331642171496288) (668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465 + (2620878551174710131493916643923453971355151789252926489567245077083778890212852369253331642171496288 : Int) * 3) * (668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465 : Int) = (225586436082621322829736109210401779393096541150206806850179348102521655725465600955468461195308729443 : Int) * 3 * 668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH2)) = N3.frac (225586436082621322829736109210401779393096541150206806850179348102521655725465600955468461195308729443) (668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (225586436082621322829736109210401779393096541150206806850179348102521655725465600955468461195308729443 : Int) * 668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465 = (225586436082621322829736109210401779393096541150206806850179348102521655725465600955468461195308729443 : Int) * 668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH2)) = q11EdgeS003G032082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P03LogY ^ 2) 1 4 q11EdgeS003G032082P03LogH2 q11EdgeS003G032082P03LogH1 q11EdgeS003G032082P03LogH2_exact hBridge32
theorem q11EdgeS003G032082P03LogH0_exact : hsum (q11EdgeS003G032082P03LogY ^ 2) 0 6 = q11EdgeS003G032082P03LogH0 := by
  have hBridge1 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt2 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge6 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge8 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P03LogH0 = N3.frac (2509536928115367196287079144733762645991844402662060074732947385589768472454354842560869061959507580274352961217875354950012908) (2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P03LogH1 = N3.frac (225586436082621322829736109210401779393096541150206806850179348102521655725465600955468461195308729443) (668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465) := rfl
  have hInt19 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72016031595122542620001 : Int) * (225586436082621322829736109210401779393096541150206806850179348102521655725465600955468461195308729443 : Int) * (2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465 : Int) = (16245839908357149168241222986212169345471538933767213504751455616562107989490068576142117966584067999509591683461011669389443 : Int) * 3727468217978556768693601 * 668896672594339838094726577699434976265224168082861641081836309076313630505758245758645388659411699465 := rfl
  have hBridge23 : ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH1) = N3.frac (16245839908357149168241222986212169345471538933767213504751455616562107989490068576142117966584067999509591683461011669389443) (2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465 + (16245839908357149168241222986212169345471538933767213504751455616562107989490068576142117966584067999509591683461011669389443 : Int) * 1) * (2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465 : Int) = (2509536928115367196287079144733762645991844402662060074732947385589768472454354842560869061959507580274352961217875354950012908 : Int) * 1 * 2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH1)) = N3.frac (2509536928115367196287079144733762645991844402662060074732947385589768472454354842560869061959507580274352961217875354950012908) (2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2509536928115367196287079144733762645991844402662060074732947385589768472454354842560869061959507580274352961217875354950012908 : Int) * 2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465 = (2509536928115367196287079144733762645991844402662060074732947385589768472454354842560869061959507580274352961217875354950012908 : Int) * 2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P03LogY ^ 2) * q11EdgeS003G032082P03LogH1)) = q11EdgeS003G032082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P03LogY ^ 2) 0 5 q11EdgeS003G032082P03LogH1 q11EdgeS003G032082P03LogH0 q11EdgeS003G032082P03LogH1_exact hBridge32
theorem q11EdgeS003G032082P03LogP0_exact : (q11EdgeS003G032082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P03LogP0 := by
  have hBridge1 : q11EdgeS003G032082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082P03LogP1_exact : (q11EdgeS003G032082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P03LogP1 := by
  have hBridge1 : q11EdgeS003G032082P03LogP1 = N3.frac (72016031595122542620001) (3727468217978556768693601) := rfl
  have hBridge2 : q11EdgeS003G032082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt4 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge8 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge10 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (72016031595122542620001 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1 * 3727468217978556768693601 := rfl
  have hBridge15 : (q11EdgeS003G032082P03LogP0 * (q11EdgeS003G032082P03LogY ^ 2)) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72016031595122542620001 : Int) * 3727468217978556768693601 = (72016031595122542620001 : Int) * 3727468217978556768693601 := rfl
  have hBridge19 : (q11EdgeS003G032082P03LogP0 * (q11EdgeS003G032082P03LogY ^ 2)) = q11EdgeS003G032082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P03LogY ^ 2) 0 q11EdgeS003G032082P03LogP0 q11EdgeS003G032082P03LogP1 q11EdgeS003G032082P03LogP0_exact hBridge19
theorem q11EdgeS003G032082P03LogP2_exact : (q11EdgeS003G032082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P03LogP2 := by
  have hBridge1 : q11EdgeS003G032082P03LogP2 = N3.frac (5186308806709688310412467206556906709485240001) (13894019316040237597628810027114895730164218347201) := rfl
  have hBridge2 : q11EdgeS003G032082P03LogP1 = N3.frac (72016031595122542620001) (3727468217978556768693601) := rfl
  have hBridge3 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt4 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge8 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge10 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge9.trans hBridge8
  have hInt11 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13894019316040237597628810027114895730164218347201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72016031595122542620001 : Int) * (72016031595122542620001 : Int) * (13894019316040237597628810027114895730164218347201 : Int) = (5186308806709688310412467206556906709485240001 : Int) * 3727468217978556768693601 * 3727468217978556768693601 := rfl
  have hBridge15 : (q11EdgeS003G032082P03LogP1 * (q11EdgeS003G032082P03LogY ^ 2)) = N3.frac (5186308806709688310412467206556906709485240001) (13894019316040237597628810027114895730164218347201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13894019316040237597628810027114895730164218347201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13894019316040237597628810027114895730164218347201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5186308806709688310412467206556906709485240001 : Int) * 13894019316040237597628810027114895730164218347201 = (5186308806709688310412467206556906709485240001 : Int) * 13894019316040237597628810027114895730164218347201 := rfl
  have hBridge19 : (q11EdgeS003G032082P03LogP1 * (q11EdgeS003G032082P03LogY ^ 2)) = q11EdgeS003G032082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P03LogY ^ 2) 1 q11EdgeS003G032082P03LogP1 q11EdgeS003G032082P03LogP2 q11EdgeS003G032082P03LogP1_exact hBridge19
theorem q11EdgeS003G032082P03LogP3_exact : (q11EdgeS003G032082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P03LogP3 := by
  have hBridge1 : q11EdgeS003G032082P03LogP3 = N3.frac (373497378886067205224574870923051611456222507092656288662760827860001) (51789515420520150584360635092714239683228617073823414819037944416204960801) := rfl
  have hBridge2 : q11EdgeS003G032082P03LogP2 = N3.frac (5186308806709688310412467206556906709485240001) (13894019316040237597628810027114895730164218347201) := rfl
  have hBridge3 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt4 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge8 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge10 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge9.trans hBridge8
  have hInt11 : (13894019316040237597628810027114895730164218347201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51789515420520150584360635092714239683228617073823414819037944416204960801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5186308806709688310412467206556906709485240001 : Int) * (72016031595122542620001 : Int) * (51789515420520150584360635092714239683228617073823414819037944416204960801 : Int) = (373497378886067205224574870923051611456222507092656288662760827860001 : Int) * 13894019316040237597628810027114895730164218347201 * 3727468217978556768693601 := rfl
  have hBridge15 : (q11EdgeS003G032082P03LogP2 * (q11EdgeS003G032082P03LogY ^ 2)) = N3.frac (373497378886067205224574870923051611456222507092656288662760827860001) (51789515420520150584360635092714239683228617073823414819037944416204960801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51789515420520150584360635092714239683228617073823414819037944416204960801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51789515420520150584360635092714239683228617073823414819037944416204960801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (373497378886067205224574870923051611456222507092656288662760827860001 : Int) * 51789515420520150584360635092714239683228617073823414819037944416204960801 = (373497378886067205224574870923051611456222507092656288662760827860001 : Int) * 51789515420520150584360635092714239683228617073823414819037944416204960801 := rfl
  have hBridge19 : (q11EdgeS003G032082P03LogP2 * (q11EdgeS003G032082P03LogY ^ 2)) = q11EdgeS003G032082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P03LogY ^ 2) 2 q11EdgeS003G032082P03LogP2 q11EdgeS003G032082P03LogP3 q11EdgeS003G032082P03LogP2_exact hBridge19
theorem q11EdgeS003G032082P03LogP4_exact : (q11EdgeS003G032082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P03LogP4 := by
  have hBridge1 : q11EdgeS003G032082P03LogP4 = N3.frac (26897799038554471104118537829040714824721281167868837449746382985973491917299591276570480001) (193043772754499231773369863693920628070771765680479550095768054567478681242643072369017428184534401) := rfl
  have hBridge2 : q11EdgeS003G032082P03LogP3 = N3.frac (373497378886067205224574870923051611456222507092656288662760827860001) (51789515420520150584360635092714239683228617073823414819037944416204960801) := rfl
  have hBridge3 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt4 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge8 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge10 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge9.trans hBridge8
  have hInt11 : (51789515420520150584360635092714239683228617073823414819037944416204960801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (193043772754499231773369863693920628070771765680479550095768054567478681242643072369017428184534401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (373497378886067205224574870923051611456222507092656288662760827860001 : Int) * (72016031595122542620001 : Int) * (193043772754499231773369863693920628070771765680479550095768054567478681242643072369017428184534401 : Int) = (26897799038554471104118537829040714824721281167868837449746382985973491917299591276570480001 : Int) * 51789515420520150584360635092714239683228617073823414819037944416204960801 * 3727468217978556768693601 := rfl
  have hBridge15 : (q11EdgeS003G032082P03LogP3 * (q11EdgeS003G032082P03LogY ^ 2)) = N3.frac (26897799038554471104118537829040714824721281167868837449746382985973491917299591276570480001) (193043772754499231773369863693920628070771765680479550095768054567478681242643072369017428184534401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (193043772754499231773369863693920628070771765680479550095768054567478681242643072369017428184534401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (193043772754499231773369863693920628070771765680479550095768054567478681242643072369017428184534401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26897799038554471104118537829040714824721281167868837449746382985973491917299591276570480001 : Int) * 193043772754499231773369863693920628070771765680479550095768054567478681242643072369017428184534401 = (26897799038554471104118537829040714824721281167868837449746382985973491917299591276570480001 : Int) * 193043772754499231773369863693920628070771765680479550095768054567478681242643072369017428184534401 := rfl
  have hBridge19 : (q11EdgeS003G032082P03LogP3 * (q11EdgeS003G032082P03LogY ^ 2)) = q11EdgeS003G032082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P03LogY ^ 2) 3 q11EdgeS003G032082P03LogP3 q11EdgeS003G032082P03LogP4 q11EdgeS003G032082P03LogP3_exact hBridge19
theorem q11EdgeS003G032082P03LogP5_exact : (q11EdgeS003G032082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P03LogP5 := by
  have hBridge1 : q11EdgeS003G032082P03LogP5 = N3.frac (1937072745399795540929159998622250360245756551473243923875746770293451344692798853787166759728209022420256713100001) (719564527621070720669217293433636501196644405116390436140893486283753640538200511972504168540526266168785965233597213068001) := rfl
  have hBridge2 : q11EdgeS003G032082P03LogP4 = N3.frac (26897799038554471104118537829040714824721281167868837449746382985973491917299591276570480001) (193043772754499231773369863693920628070771765680479550095768054567478681242643072369017428184534401) := rfl
  have hBridge3 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt4 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge8 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge10 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge9.trans hBridge8
  have hInt11 : (193043772754499231773369863693920628070771765680479550095768054567478681242643072369017428184534401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (719564527621070720669217293433636501196644405116390436140893486283753640538200511972504168540526266168785965233597213068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26897799038554471104118537829040714824721281167868837449746382985973491917299591276570480001 : Int) * (72016031595122542620001 : Int) * (719564527621070720669217293433636501196644405116390436140893486283753640538200511972504168540526266168785965233597213068001 : Int) = (1937072745399795540929159998622250360245756551473243923875746770293451344692798853787166759728209022420256713100001 : Int) * 193043772754499231773369863693920628070771765680479550095768054567478681242643072369017428184534401 * 3727468217978556768693601 := rfl
  have hBridge15 : (q11EdgeS003G032082P03LogP4 * (q11EdgeS003G032082P03LogY ^ 2)) = N3.frac (1937072745399795540929159998622250360245756551473243923875746770293451344692798853787166759728209022420256713100001) (719564527621070720669217293433636501196644405116390436140893486283753640538200511972504168540526266168785965233597213068001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (719564527621070720669217293433636501196644405116390436140893486283753640538200511972504168540526266168785965233597213068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (719564527621070720669217293433636501196644405116390436140893486283753640538200511972504168540526266168785965233597213068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1937072745399795540929159998622250360245756551473243923875746770293451344692798853787166759728209022420256713100001 : Int) * 719564527621070720669217293433636501196644405116390436140893486283753640538200511972504168540526266168785965233597213068001 = (1937072745399795540929159998622250360245756551473243923875746770293451344692798853787166759728209022420256713100001 : Int) * 719564527621070720669217293433636501196644405116390436140893486283753640538200511972504168540526266168785965233597213068001 := rfl
  have hBridge19 : (q11EdgeS003G032082P03LogP4 * (q11EdgeS003G032082P03LogY ^ 2)) = q11EdgeS003G032082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P03LogY ^ 2) 4 q11EdgeS003G032082P03LogP4 q11EdgeS003G032082P03LogP5 q11EdgeS003G032082P03LogP4_exact hBridge19
theorem q11EdgeS003G032082P03LogP6_exact : (q11EdgeS003G032082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P03LogP6 := by
  have hBridge1 : q11EdgeS003G032082P03LogP6 = N3.frac (139500292034762440551448323083385314709629831885014459321037496190554687268604011266707858892141243707349063206895267618249877701255720001) (2682153907492294469819204800580645201620591228162897728860420049154293784032027339123830348497518330936017566729013087654436155329835683361946561601) := rfl
  have hBridge2 : q11EdgeS003G032082P03LogP5 = N3.frac (1937072745399795540929159998622250360245756551473243923875746770293451344692798853787166759728209022420256713100001) (719564527621070720669217293433636501196644405116390436140893486283753640538200511972504168540526266168785965233597213068001) := rfl
  have hBridge3 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hInt4 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge8 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge10 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge9.trans hBridge8
  have hInt11 : (719564527621070720669217293433636501196644405116390436140893486283753640538200511972504168540526266168785965233597213068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2682153907492294469819204800580645201620591228162897728860420049154293784032027339123830348497518330936017566729013087654436155329835683361946561601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1937072745399795540929159998622250360245756551473243923875746770293451344692798853787166759728209022420256713100001 : Int) * (72016031595122542620001 : Int) * (2682153907492294469819204800580645201620591228162897728860420049154293784032027339123830348497518330936017566729013087654436155329835683361946561601 : Int) = (139500292034762440551448323083385314709629831885014459321037496190554687268604011266707858892141243707349063206895267618249877701255720001 : Int) * 719564527621070720669217293433636501196644405116390436140893486283753640538200511972504168540526266168785965233597213068001 * 3727468217978556768693601 := rfl
  have hBridge15 : (q11EdgeS003G032082P03LogP5 * (q11EdgeS003G032082P03LogY ^ 2)) = N3.frac (139500292034762440551448323083385314709629831885014459321037496190554687268604011266707858892141243707349063206895267618249877701255720001) (2682153907492294469819204800580645201620591228162897728860420049154293784032027339123830348497518330936017566729013087654436155329835683361946561601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2682153907492294469819204800580645201620591228162897728860420049154293784032027339123830348497518330936017566729013087654436155329835683361946561601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2682153907492294469819204800580645201620591228162897728860420049154293784032027339123830348497518330936017566729013087654436155329835683361946561601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139500292034762440551448323083385314709629831885014459321037496190554687268604011266707858892141243707349063206895267618249877701255720001 : Int) * 2682153907492294469819204800580645201620591228162897728860420049154293784032027339123830348497518330936017566729013087654436155329835683361946561601 = (139500292034762440551448323083385314709629831885014459321037496190554687268604011266707858892141243707349063206895267618249877701255720001 : Int) * 2682153907492294469819204800580645201620591228162897728860420049154293784032027339123830348497518330936017566729013087654436155329835683361946561601 := rfl
  have hBridge19 : (q11EdgeS003G032082P03LogP5 * (q11EdgeS003G032082P03LogY ^ 2)) = q11EdgeS003G032082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P03LogY ^ 2) 5 q11EdgeS003G032082P03LogP5 q11EdgeS003G032082P03LogP6 q11EdgeS003G032082P03LogP5_exact hBridge19
def q11EdgeS003G032082P03LogPositive : QI := ⟨((1216595970977 : Rat) / 1099511627776), ((1216595971011 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G032082P03LogPositive_exact : logPos q11EdgeS003G032082P03LogArgument q11EdgeS003G032082P03LogK = q11EdgeS003G032082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082P03LogArgument q11EdgeS003G032082P03LogK q11EdgeS003G032082P03LogDown q11EdgeS003G032082P03LogUp q11EdgeS003G032082P03LogY q11EdgeS003G032082P03LogH0 q11EdgeS003G032082P03LogP6 q11EdgeS003G032082P03LogPositive
    q11EdgeS003G032082P03LogDown_exact q11EdgeS003G032082P03LogUp_exact q11EdgeS003G032082P03LogY_exact q11EdgeS003G032082P03LogH0_exact q11EdgeS003G032082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P03LogDown = N3.frac (831153599025) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082P03LogUp = N3.frac (415576799513) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G032082P03LogY = N3.frac (-268358028751) (1930665226801) := rfl
  have hBridge7 : q11EdgeS003G032082P03LogH0 = N3.frac (2509536928115367196287079144733762645991844402662060074732947385589768472454354842560869061959507580274352961217875354950012908) (2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465) := rfl
  have hBridge8 : q11EdgeS003G032082P03LogP6 = N3.frac (139500292034762440551448323083385314709629831885014459321037496190554687268604011266707858892141243707349063206895267618249877701255720001) (2682153907492294469819204800580645201620591228162897728860420049154293784032027339123830348497518330936017566729013087654436155329835683361946561601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (831153599025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831153599024 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1930665226801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1930665226800 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-268358028751 : Int) * 1 < (0 : Int) * 1930665226801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268358028750 rfl
  have hBridge16 : q11EdgeS003G032082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G032082P03LogY) = N3.frac (268358028751) (1930665226801) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-268358028751) (1930665226801))
  have hInt18 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-268358028751 : Int) * (2509536928115367196287079144733762645991844402662060074732947385589768472454354842560869061959507580274352961217875354950012908 : Int) * (4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465 : Int) = (-673454383106879930306130245572275566393489215121103538472073503149069370822339108375105778196875935625067252434428582478809894132885117908 : Int) * 1930665226801 * 2493291088207010047118837921747550476646372863728292861228195929973206364464864773984726943992923512274843369534414343280623465 := rfl
  have hBridge22 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogH0) = N3.frac (-673454383106879930306130245572275566393489215121103538472073503149069370822339108375105778196875935625067252434428582478809894132885117908) (4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-673454383106879930306130245572275566393489215121103538472073503149069370822339108375105778196875935625067252434428582478809894132885117908 : Int) * (4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465 : Int) = (-1346908766213759860612260491144551132786978430242207076944147006298138741644678216750211556393751871250134504868857164957619788265770235816 : Int) * 1 * 4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogH0)) = N3.frac (-1346908766213759860612260491144551132786978430242207076944147006298138741644678216750211556393751871250134504868857164957619788265770235816) (4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2682153907492294469819204800580645201620591228162897728860420049154293784032027339123830348497518330936017566729013087654436155329835683361946561601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5178341282123799075733373085778499344677731136272832082263670677472602176791178574937342460405808097982241330088590204583249272943651674580055380526236782668401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (268358028751 : Int) * (139500292034762440551448323083385314709629831885014459321037496190554687268604011266707858892141243707349063206895267618249877701255720001 : Int) * (5178341282123799075733373085778499344677731136272832082263670677472602176791178574937342460405808097982241330088590204583249272943651674580055380526236782668401 : Int) = (37436023380637675312960497380701853255258025641566006800525700341853927740665848915145115525694890886769677734068916488944139972455816296831563748751 : Int) * 1930665226801 * 2682153907492294469819204800580645201620591228162897728860420049154293784032027339123830348497518330936017566729013087654436155329835683361946561601 := rfl
  have hBridge32 : ((-q11EdgeS003G032082P03LogY) * q11EdgeS003G032082P03LogP6) = N3.frac (37436023380637675312960497380701853255258025641566006800525700341853927740665848915145115525694890886769677734068916488944139972455816296831563748751) (5178341282123799075733373085778499344677731136272832082263670677472602176791178574937342460405808097982241330088590204583249272943651674580055380526236782668401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1930665226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-268358028751 : Int) * (-268358028751 : Int) * (3727468217978556768693601 : Int) = (72016031595122542620001 : Int) * 1930665226801 * 1930665226801 := rfl
  have hBridge37 : (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) = N3.frac (72016031595122542620001) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G032082P03LogY ^ 2) = (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogY) := pow_two q11EdgeS003G032082P03LogY
  have hBridge39 : (q11EdgeS003G032082P03LogY ^ 2) = N3.frac (72016031595122542620001) (3727468217978556768693601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3727468217978556768693601 - (72016031595122542620001 : Int) * 1) * (3727468217978556768693601 : Int) = (3655452186383434226073600 : Int) * 1 * 3727468217978556768693601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G032082P03LogY ^ 2)) = N3.frac (3655452186383434226073600) (3727468217978556768693601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5178341282123799075733373085778499344677731136272832082263670677472602176791178574937342460405808097982241330088590204583249272943651674580055380526236782668401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3727468217978556768693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5078293859161197646389780657341491523113331173849739098618810647466007466139704407618907062709065057328662865400567330714018465786496148663696806920830163353600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3655452186383434226073600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (37436023380637675312960497380701853255258025641566006800525700341853927740665848915145115525694890886769677734068916488944139972455816296831563748751 : Int) * 3727468217978556768693601 * (5078293859161197646389780657341491523113331173849739098618810647466007466139704407618907062709065057328662865400567330714018465786496148663696806920830163353600 : Int) = (37436023380637675312960497380701853255258025641566006800525700341853927740665848915145115525694890886769677734068916488944139972455816296831563748751 : Int) * 5178341282123799075733373085778499344677731136272832082263670677472602176791178574937342460405808097982241330088590204583249272943651674580055380526236782668401 * (3655452186383434226073600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G032082P03LogY) * q11EdgeS003G032082P03LogP6) / ((1 : Rat) - (q11EdgeS003G032082P03LogY ^ 2))) = N3.frac (37436023380637675312960497380701853255258025641566006800525700341853927740665848915145115525694890886769677734068916488944139972455816296831563748751) (5078293859161197646389780657341491523113331173849739098618810647466007466139704407618907062709065057328662865400567330714018465786496148663696806920830163353600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5078293859161197646389780657341491523113331173849739098618810647466007466139704407618907062709065057328662865400567330714018465786496148663696806920830163353600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2539146929580598823194890328670745761556665586924869549309405323733003733069852203809453531354532528664331432700283665357009232893248074331848403460415081676800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (37436023380637675312960497380701853255258025641566006800525700341853927740665848915145115525694890886769677734068916488944139972455816296831563748751 : Int) * (2539146929580598823194890328670745761556665586924869549309405323733003733069852203809453531354532528664331432700283665357009232893248074331848403460415081676800 : Int) = (37436023380637675312960497380701853255258025641566006800525700341853927740665848915145115525694890886769677734068916488944139972455816296831563748751 : Int) * 1 * 5078293859161197646389780657341491523113331173849739098618810647466007466139704407618907062709065057328662865400567330714018465786496148663696806920830163353600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G032082P03LogY) * q11EdgeS003G032082P03LogP6) / ((1 : Rat) - (q11EdgeS003G032082P03LogY ^ 2)))) = N3.frac (37436023380637675312960497380701853255258025641566006800525700341853927740665848915145115525694890886769677734068916488944139972455816296831563748751) (2539146929580598823194890328670745761556665586924869549309405323733003733069852203809453531354532528664331432700283665357009232893248074331848403460415081676800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G032082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G032082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G032082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G032082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((415576799513 : Int) * 1099511627776 - (831153599025 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G032082P03LogUp - q11EdgeS003G032082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (831153599025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (831153599025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (831153599025 : Int) = (1 : Int) * 1099511627776 * (831153599025 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G032082P03LogUp - q11EdgeS003G032082P03LogDown) / q11EdgeS003G032082P03LogDown) = N3.frac (1) (831153599025) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2539146929580598823194890328670745761556665586924869549309405323733003733069852203809453531354532528664331432700283665357009232893248074331848403460415081676800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1346908766213759860612260491144551132786978430242207076944147006298138741644678216750211556393751871250134504868857164957619788265770235816 : Int) * 2539146929580598823194890328670745761556665586924869549309405323733003733069852203809453531354532528664331432700283665357009232893248074331848403460415081676800 - (37436023380637675312960497380701853255258025641566006800525700341853927740665848915145115525694890886769677734068916488944139972455816296831563748751 : Int) * 4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465) * (586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800 : Int) = (-164118686485817799604896081619055401348555120269616658240931402558371934256620303841188038440256137510362316433387751588582827391659233371776726993111628818363401 : Int) * 4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465 * 2539146929580598823194890328670745761556665586924869549309405323733003733069852203809453531354532528664331432700283665357009232893248074331848403460415081676800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P03LogY) * q11EdgeS003G032082P03LogP6) / ((1 : Rat) - (q11EdgeS003G032082P03LogY ^ 2))))) = N3.frac (-164118686485817799604896081619055401348555120269616658240931402558371934256620303841188038440256137510362316433387751588582827391659233371776726993111628818363401) (586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G032082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11187418760931364596519845312556119364158434878914735143479778857847668883116452390288996996744098932675563067508039983701117187468343833363666175829999616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-164118686485817799604896081619055401348555120269616658240931402558371934256620303841188038440256137510362316433387751588582827391659233371776726993111628818363401 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800) * (11187418760931364596519845312556119364158434878914735143479778857847668883116452390288996996744098932675563067508039983701117187468343833363666175829999616000000000000000000000 : Int) = (12378740020888945404119908145493236435761450309962242091675365083871154701789974094099581316043213664008053609155024018878656590204917993128405266263445382565214205632845414619 : Int) * 586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P03LogY) * q11EdgeS003G032082P03LogP6) / ((1 : Rat) - (q11EdgeS003G032082P03LogY ^ 2))))) + ((q11EdgeS003G032082P03LogK : Rat) * L2.lo)) = N3.frac (12378740020888945404119908145493236435761450309962242091675365083871154701789974094099581316043213664008053609155024018878656590204917993128405266263445382565214205632845414619) (11187418760931364596519845312556119364158434878914735143479778857847668883116452390288996996744098932675563067508039983701117187468343833363666175829999616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2539146929580598823194890328670745761556665586924869549309405323733003733069852203809453531354532528664331432700283665357009232893248074331848403460415081676800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1346908766213759860612260491144551132786978430242207076944147006298138741644678216750211556393751871250134504868857164957619788265770235816 : Int) * 2539146929580598823194890328670745761556665586924869549309405323733003733069852203809453531354532528664331432700283665357009232893248074331848403460415081676800 + (37436023380637675312960497380701853255258025641566006800525700341853927740665848915145115525694890886769677734068916488944139972455816296831563748751 : Int) * 4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465) * (586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800 : Int) = (-164118686468522356803041475624467651558670864065687450394527907416529060698683789225000416241459094137491276843700160475442987973767040704502139863975446366440439 : Int) * 4813710404294099149058776912790294031260665118823996403363684114557785579502734815861018449834153297365155981488911121844592372442907485465 * 2539146929580598823194890328670745761556665586924869549309405323733003733069852203809453531354532528664331432700283665357009232893248074331848403460415081676800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P03LogY) * q11EdgeS003G032082P03LogP6) / ((1 : Rat) - (q11EdgeS003G032082P03LogY ^ 2))))) = N3.frac (-164118686468522356803041475624467651558670864065687450394527907416529060698683789225000416241459094137491276843700160475442987973767040704502139863975446366440439) (586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (831153599025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-164118686468522356803041475624467651558670864065687450394527907416529060698683789225000416241459094137491276843700160475442987973767040704502139863975446366440439 : Int) * 831153599025 + (1 : Int) * 586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800) * (586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800 : Int) = (-164118686467816659394739119355719231257113303507761440936640094517287464191680895347542678719054958668322967765136869752100185894877288967018420549979473405070327 : Int) * 586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800 * 831153599025 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P03LogY) * q11EdgeS003G032082P03LogP6) / ((1 : Rat) - (q11EdgeS003G032082P03LogY ^ 2))))) + ((q11EdgeS003G032082P03LogUp - q11EdgeS003G032082P03LogDown) / q11EdgeS003G032082P03LogDown)) = N3.frac (-164118686467816659394739119355719231257113303507761440936640094517287464191680895347542678719054958668322967765136869752100185894877288967018420549979473405070327) (586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G032082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11187418760931364596519845312556119364158434878914735143479778857847668883116452390288996996744098932675563067508039983701117187468343833363666175829999616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-164118686467816659394739119355719231257113303507761440936640094517287464191680895347542678719054958668322967765136869752100185894877288967018420549979473405070327 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800) * (11187418760931364596519845312556119364158434878914735143479778857847668883116452390288996996744098932675563067508039983701117187468343833363666175829999616000000000000000000000 : Int) = (12378740021232289905831372992005123161144405023663511276667783135442881687658816290625345923394124815134902138965675337709634270767690275884318899776492334309949693807259320101 : Int) * 586542940733118328158019665922942270919589750579644865890472629782323862339135859079983765742897014121460560953765526697469132798340305170656981199355883867340800 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P03LogY) * q11EdgeS003G032082P03LogP6) / ((1 : Rat) - (q11EdgeS003G032082P03LogY ^ 2))))) + ((q11EdgeS003G032082P03LogUp - q11EdgeS003G032082P03LogDown) / q11EdgeS003G032082P03LogDown)) + ((q11EdgeS003G032082P03LogK : Rat) * L2.hi)) = N3.frac (12378740021232289905831372992005123161144405023663511276667783135442881687658816290625345923394124815134902138965675337709634270767690275884318899776492334309949693807259320101) (11187418760931364596519845312556119364158434878914735143479778857847668883116452390288996996744098932675563067508039983701117187468343833363666175829999616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11187418760931364596519845312556119364158434878914735143479778857847668883116452390288996996744098932675563067508039983701117187468343833363666175829999616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1216595970977 : Int) * 11187418760931364596519845312556119364158434878914735143479778857847668883116452390288996996744098932675563067508039983701117187468343833363666175829999616000000000000000000000 ≤ (12378740020888945404119908145493236435761450309962242091675365083871154701789974094099581316043213664008053609155024018878656590204917993128405266263445382565214205632845414619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1920859651211298659815744241061754359228925441996712197827288406760759553066782949426210678284165540367651200649142872606057624044317755940738117292576877488650038314316857344 rfl
  have hInt115 : (12378740020888945404119908145493236435761450309962242091675365083871154701789974094099581316043213664008053609155024018878656590204917993128405266263445382565214205632845414619 : Int) * 1099511627776 < ((1216595970977 : Int)+1) * 11187418760931364596519845312556119364158434878914735143479778857847668883116452390288996996744098932675563067508039983701117187468343833363666175829999616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9266559109720065936704101071494365004929509436918022945652490451086909330049669440862786318459933392307911866858897111095059563424026077422928058537422738511349961685683142655 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P03LogY) * q11EdgeS003G032082P03LogP6) / ((1 : Rat) - (q11EdgeS003G032082P03LogY ^ 2))))) + ((q11EdgeS003G032082P03LogK : Rat) * L2.lo))) = N3.frac (1216595970977) 1099511627776 := root129_rdn_cert (1216595970977 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11187418760931364596519845312556119364158434878914735143479778857847668883116452390288996996744098932675563067508039983701117187468343833363666175829999616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1216595971011 : Int)-1) * 11187418760931364596519845312556119364158434878914735143479778857847668883116452390288996996744098932675563067508039983701117187468343833363666175829999616000000000000000000000 < (12378740021232289905831372992005123161144405023663511276667783135442881687658816290625345923394124815134902138965675337709634270767690275884318899776492334309949693807259320101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10247312505188598244347418085448649568175105825972894564910439549904519552742589421299124797960064431175762603493254379567898797758905728940713561271629390692481849597546725375 rfl
  have hInt119 : (12378740021232289905831372992005123161144405023663511276667783135442881687658816290625345923394124815134902138965675337709634270767690275884318899776492334309949693807259320101 : Int) * 1099511627776 ≤ (1216595971011 : Int) * 11187418760931364596519845312556119364158434878914735143479778857847668883116452390288996996744098932675563067508039983701117187468343833363666175829999616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 940106255742766352172427227107469795983329052941840578569339307943149330373862968989872198784034501499800464014785604133218389709438104422952614558370225307518150402453274624 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P03LogY) * q11EdgeS003G032082P03LogP6) / ((1 : Rat) - (q11EdgeS003G032082P03LogY ^ 2))))) + ((q11EdgeS003G032082P03LogUp - q11EdgeS003G032082P03LogDown) / q11EdgeS003G032082P03LogDown)) + ((q11EdgeS003G032082P03LogK : Rat) * L2.hi))) = N3.frac (1216595971011) 1099511627776 := root129_rup_cert (1216595971011 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G032082P03LogPositive.lo = N3.frac (1216595970977) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G032082P03LogPositive.hi = N3.frac (1216595971011) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1216595970977 : Int) * 1099511627776 = (1216595970977 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P03LogY) * q11EdgeS003G032082P03LogP6) / ((1 : Rat) - (q11EdgeS003G032082P03LogY ^ 2))))) + ((q11EdgeS003G032082P03LogK : Rat) * L2.lo))) = q11EdgeS003G032082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1216595971011 : Int) * 1099511627776 = (1216595971011 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G032082P03LogY * q11EdgeS003G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P03LogY) * q11EdgeS003G032082P03LogP6) / ((1 : Rat) - (q11EdgeS003G032082P03LogY ^ 2))))) + ((q11EdgeS003G032082P03LogUp - q11EdgeS003G032082P03LogDown) / q11EdgeS003G032082P03LogDown)) + ((q11EdgeS003G032082P03LogK : Rat) * L2.hi))) = q11EdgeS003G032082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G032082P03LogValue : QI := ⟨((1216595970977 : Rat) / 1099511627776), ((1216595971011 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G032082P03LogValue_exact : logI q11EdgeS003G032082P03LogArgument = q11EdgeS003G032082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082P03LogArgument q11EdgeS003G032082P03LogK q11EdgeS003G032082P03LogPositive q11EdgeS003G032082P03LogValue q11EdgeS003G032082P03LogK_exact q11EdgeS003G032082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P03LogArgument = N3.frac (319900092316920105370781127994075516684321) (105796892307672498287335583716462126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (105796892307672498287335583716462126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105796892307672498287335583716462126562499 rfl
  have hInt7 : (0 : Int) * 105796892307672498287335583716462126562500 < (319900092316920105370781127994075516684321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319900092316920105370781127994075516684320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P03LogPositive.lo = N3.frac (1216595970977) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G032082P03LogPositive.hi = N3.frac (1216595971011) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G032082P03LogValue.lo = N3.frac (1216595970977) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G032082P03LogValue.hi = N3.frac (1216595971011) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1216595970977 : Int) * 1099511627776 = (1216595970977 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G032082P03LogPositive.lo = q11EdgeS003G032082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1216595971011 : Int) * 1099511627776 = (1216595971011 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G032082P03LogPositive.hi = q11EdgeS003G032082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082P03AtanMagnitude : Rat := ((546792581925518742639 : Rat) / 144630441706250000000)
def q11EdgeS003G032082P03AtanReduced : Rat := ((144630441706250000000 : Rat) / 546792581925518742639)
def q11EdgeS003G032082P03AtanRatio : Rat := ((31729184899481257361 : Rat) / 2331800769408324970556)
def q11EdgeS003G032082P03AtanDown : Rat := ((14961230047 : Rat) / 1099511627776)
def q11EdgeS003G032082P03AtanUp : Rat := ((467538439 : Rat) / 34359738368)
def q11EdgeS003G032082P03AtanIndex : Nat := 1
theorem q11EdgeS003G032082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082P03AtanArgument = q11EdgeS003G032082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082P03AtanArgument = N3.frac (546792581925518742639) (144630441706250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144630441706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144630441706249999999 rfl
  have hInt5 : (0 : Int) * 144630441706250000000 ≤ (546792581925518742639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546792581925518742639 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082P03AtanMagnitude = N3.frac (546792581925518742639) (144630441706250000000) := rfl
  have hInt8 : (144630441706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144630441706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (546792581925518742639 : Int) * 144630441706250000000 = (546792581925518742639 : Int) * 144630441706250000000 := rfl
  have hBridge11 : q11EdgeS003G032082P03AtanArgument = q11EdgeS003G032082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082P03AtanMagnitude = q11EdgeS003G032082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G032082P03AtanMagnitude = N3.frac (546792581925518742639) (144630441706250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144630441706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144630441706249999999 rfl
  have hInt5 : (1 : Int) * 144630441706250000000 < (546792581925518742639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402162140219268742638 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (144630441706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (546792581925518742639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (546792581925518742639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 144630441706250000000 * (546792581925518742639 : Int) = (144630441706250000000 : Int) * 1 * (546792581925518742639 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082P03AtanMagnitude) = N3.frac (144630441706250000000) (546792581925518742639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082P03AtanReduced = N3.frac (144630441706250000000) (546792581925518742639) := rfl
  have hInt14 : (546792581925518742639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (546792581925518742639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (144630441706250000000 : Int) * 546792581925518742639 = (144630441706250000000 : Int) * 546792581925518742639 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082P03AtanMagnitude) = q11EdgeS003G032082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082P03AtanIndex_exact : atIdx q11EdgeS003G032082P03AtanReduced = q11EdgeS003G032082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G032082P03AtanReduced = N3.frac (144630441706250000000) (546792581925518742639) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (546792581925518742639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546792581925518742638 rfl
  have hInt12 : (1 : Int) * 546792581925518742639 ≤ (144630441706250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610250951724481257361 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (546792581925518742639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546792581925518742638 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (144630441706250000000 : Int) * 8 < (3 : Int) * 546792581925518742639 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483334212126556227916 rfl
  have hBridge25 : q11EdgeS003G032082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G032082P03AtanIndex]
theorem q11EdgeS003G032082P03AtanRatio_exact : (q11EdgeS003G032082P03AtanReduced - (q11EdgeS003G032082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082P03AtanReduced * ((q11EdgeS003G032082P03AtanIndex : Rat) / 4)) = q11EdgeS003G032082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G032082P03AtanReduced = N3.frac (144630441706250000000) (546792581925518742639) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G032082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G032082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G032082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (546792581925518742639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2187170327702074970556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((144630441706250000000 : Int) * 4 - (1 : Int) * 546792581925518742639) * (2187170327702074970556 : Int) = (31729184899481257361 : Int) * 546792581925518742639 * 4 := rfl
  have hBridge16 : (q11EdgeS003G032082P03AtanReduced - ((q11EdgeS003G032082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (31729184899481257361) (2187170327702074970556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (546792581925518742639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (546792581925518742639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144630441706250000000 : Int) * (1 : Int) * (546792581925518742639 : Int) = (36157610426562500000 : Int) * 546792581925518742639 * 4 := rfl
  have hBridge22 : (q11EdgeS003G032082P03AtanReduced * ((q11EdgeS003G032082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (36157610426562500000) (546792581925518742639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546792581925518742639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (546792581925518742639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 546792581925518742639 + (36157610426562500000 : Int) * 1) * (546792581925518742639 : Int) = (582950192352081242639 : Int) * 1 * 546792581925518742639 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082P03AtanReduced * ((q11EdgeS003G032082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (582950192352081242639) (546792581925518742639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2187170327702074970556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (546792581925518742639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2331800769408324970556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (582950192352081242639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (31729184899481257361 : Int) * 546792581925518742639 * (2331800769408324970556 : Int) = (31729184899481257361 : Int) * 2187170327702074970556 * (582950192352081242639 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082P03AtanReduced - ((q11EdgeS003G032082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P03AtanReduced * ((q11EdgeS003G032082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (31729184899481257361) (2331800769408324970556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082P03AtanRatio = N3.frac (31729184899481257361) (2331800769408324970556) := rfl
  have hInt35 : (2331800769408324970556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2331800769408324970556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (31729184899481257361 : Int) * 2331800769408324970556 = (31729184899481257361 : Int) * 2331800769408324970556 := rfl
  have hBridge38 : ((q11EdgeS003G032082P03AtanReduced - ((q11EdgeS003G032082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P03AtanReduced * ((q11EdgeS003G032082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082P03AtanDown_exact : rdn q11EdgeS003G032082P03AtanRatio = q11EdgeS003G032082P03AtanDown := by
  have hBridge1 : q11EdgeS003G032082P03AtanRatio = N3.frac (31729184899481257361) (2331800769408324970556) := rfl
  have hInt2 : 0 < (2331800769408324970556 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14961230047 : Int) * 2331800769408324970556 ≤ (31729184899481257361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1944766257573474563004 rfl
  have hInt4 : (31729184899481257361 : Int) * 1099511627776 < ((14961230047 : Int)+1) * 2331800769408324970556 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387034511834850407551 rfl
  have hBridge5 : (rdn q11EdgeS003G032082P03AtanRatio) = N3.frac (14961230047) 1099511627776 := root129_rdn_cert (14961230047 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14961230047 : Int) * 1099511627776 = (14961230047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082P03AtanRatio) = q11EdgeS003G032082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082P03AtanUp_exact : rup q11EdgeS003G032082P03AtanRatio = q11EdgeS003G032082P03AtanUp := by
  have hBridge1 : q11EdgeS003G032082P03AtanRatio = N3.frac (31729184899481257361) (2331800769408324970556) := rfl
  have hInt2 : 0 < (2331800769408324970556 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14961230048 : Int)-1) * 2331800769408324970556 < (31729184899481257361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1944766257573474563003 rfl
  have hInt4 : (31729184899481257361 : Int) * 1099511627776 ≤ (14961230048 : Int) * 2331800769408324970556 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 387034511834850407552 rfl
  have hBridge5 : (rup q11EdgeS003G032082P03AtanRatio) = N3.frac (14961230048) 1099511627776 := root129_rup_cert (14961230048 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P03AtanUp = N3.frac (467538439) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14961230048 : Int) * 34359738368 = (467538439 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082P03AtanRatio) = q11EdgeS003G032082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082P03AtanH0 : Rat := ((8946943665011791052234344518716824840899845805692370369597023693056851425697863830415212803653124617928371526375475665536773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G032082P03AtanH1 : Rat := ((2466790989388558334077925695825537860370053055286097818129784187667663058429629307911364369057199163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G032082P03AtanH2 : Rat := ((1224263104811565704730109979633848551649312546707552022400629104064956948613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G032082P03AtanH3 : Rat := ((144667828742236523433497123867495078012308666420159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G032082P03AtanH4 : Rat := ((13296169470120247621168055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G032082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P03AtanP1 : Rat := ((223838404519255622209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G032082P03AtanP2 : Rat := ((50103631337725915756205430067655734039681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G032082P03AtanP3 : Rat := ((11215116899257546237508697963570438871495682853905178750875329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G032082P03AtanP4 : Rat := ((2510373873226750438430799829979823033698374194325990973692513684108050363282581761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G032082P03AtanP5 : Rat := ((561918082529899895764224083836703451371186718331474941976189770224130100155565868953954923999969930049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G032082P03AtanP6 : Rat := ((125778847064012198522181662445906317390948477210478227619869771472634595107973432365570262654264185223103494920883700858241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G032082P03AtanH6_exact : hsum (-q11EdgeS003G032082P03AtanDown ^ 2) 6 0 = q11EdgeS003G032082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14961230047 : Int) * (14961230047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03AtanDown ^ 2) = (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) := pow_two q11EdgeS003G032082P03AtanDown
  have hBridge8 : (q11EdgeS003G032082P03AtanDown ^ 2) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P03AtanDown ^ 2)) = N3.frac (-223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082P03AtanH5_exact : hsum (-q11EdgeS003G032082P03AtanDown ^ 2) 5 1 = q11EdgeS003G032082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14961230047 : Int) * (14961230047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03AtanDown ^ 2) = (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) := pow_two q11EdgeS003G032082P03AtanDown
  have hBridge8 : (q11EdgeS003G032082P03AtanDown ^ 2) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P03AtanDown ^ 2)) = N3.frac (-223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-223838404519255622209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH6)) = q11EdgeS003G032082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P03AtanDown ^ 2) 5 0 q11EdgeS003G032082P03AtanH6 q11EdgeS003G032082P03AtanH5 q11EdgeS003G032082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ae71d4f0af43b59a : q11EdgeS003G032082P03AtanH4 = N3.frac (13296169470120247621168055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanH4_exact : hsum (-q11EdgeS003G032082P03AtanDown ^ 2) 4 2 = q11EdgeS003G032082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14961230047 : Int) * (14961230047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03AtanDown ^ 2) = (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) := pow_two q11EdgeS003G032082P03AtanDown
  have hBridge8 : (q11EdgeS003G032082P03AtanDown ^ 2) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P03AtanDown ^ 2)) = N3.frac (-223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P03AtanH4 = N3.frac (13296169470120247621168055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae71d4f0af43b59a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-223838404519255622209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-223838404519255622209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH5) = N3.frac (-223838404519255622209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-223838404519255622209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296169470120247621168055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH5)) = N3.frac (13296169470120247621168055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296169470120247621168055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296169470120247621168055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH5)) = q11EdgeS003G032082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P03AtanDown ^ 2) 4 1 q11EdgeS003G032082P03AtanH5 q11EdgeS003G032082P03AtanH4 q11EdgeS003G032082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7923d0dbfaa61f30 : q11EdgeS003G032082P03AtanH3 = N3.frac (144667828742236523433497123867495078012308666420159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanH3_exact : hsum (-q11EdgeS003G032082P03AtanDown ^ 2) 3 3 = q11EdgeS003G032082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14961230047 : Int) * (14961230047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03AtanDown ^ 2) = (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) := pow_two q11EdgeS003G032082P03AtanDown
  have hBridge8 : (q11EdgeS003G032082P03AtanDown ^ 2) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P03AtanDown ^ 2)) = N3.frac (-223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P03AtanH3 = N3.frac (144667828742236523433497123867495078012308666420159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7923d0dbfaa61f30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P03AtanH4 = N3.frac (13296169470120247621168055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae71d4f0af43b59a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-223838404519255622209 : Int) * (13296169470120247621168055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2976193360409352666810653059562990518379333495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH4) = N3.frac (-2976193360409352666810653059562990518379333495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2976193360409352666810653059562990518379333495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144667828742236523433497123867495078012308666420159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH4)) = N3.frac (144667828742236523433497123867495078012308666420159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144667828742236523433497123867495078012308666420159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144667828742236523433497123867495078012308666420159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH4)) = q11EdgeS003G032082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P03AtanDown ^ 2) 3 2 q11EdgeS003G032082P03AtanH4 q11EdgeS003G032082P03AtanH3 q11EdgeS003G032082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_118d21f26760d665 : q11EdgeS003G032082P03AtanH2 = N3.frac (1224263104811565704730109979633848551649312546707552022400629104064956948613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanH2_exact : hsum (-q11EdgeS003G032082P03AtanDown ^ 2) 2 4 = q11EdgeS003G032082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14961230047 : Int) * (14961230047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03AtanDown ^ 2) = (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) := pow_two q11EdgeS003G032082P03AtanDown
  have hBridge8 : (q11EdgeS003G032082P03AtanDown ^ 2) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P03AtanDown ^ 2)) = N3.frac (-223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P03AtanH2 = N3.frac (1224263104811565704730109979633848551649312546707552022400629104064956948613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_118d21f26760d665
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P03AtanH3 = N3.frac (144667828742236523433497123867495078012308666420159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7923d0dbfaa61f30
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-223838404519255622209 : Int) * (144667828742236523433497123867495078012308666420159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-32382215970927134223037676198795963826758765450383115528798686165711231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH3) = N3.frac (-32382215970927134223037676198795963826758765450383115528798686165711231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-32382215970927134223037676198795963826758765450383115528798686165711231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224263104811565704730109979633848551649312546707552022400629104064956948613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH3)) = N3.frac (1224263104811565704730109979633848551649312546707552022400629104064956948613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224263104811565704730109979633848551649312546707552022400629104064956948613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224263104811565704730109979633848551649312546707552022400629104064956948613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH3)) = q11EdgeS003G032082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P03AtanDown ^ 2) 2 3 q11EdgeS003G032082P03AtanH3 q11EdgeS003G032082P03AtanH2 q11EdgeS003G032082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e82d0b64e6a1032b : q11EdgeS003G032082P03AtanH1 = N3.frac (2466790989388558334077925695825537860370053055286097818129784187667663058429629307911364369057199163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanH1_exact : hsum (-q11EdgeS003G032082P03AtanDown ^ 2) 1 5 = q11EdgeS003G032082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14961230047 : Int) * (14961230047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03AtanDown ^ 2) = (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) := pow_two q11EdgeS003G032082P03AtanDown
  have hBridge8 : (q11EdgeS003G032082P03AtanDown ^ 2) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P03AtanDown ^ 2)) = N3.frac (-223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P03AtanH1 = N3.frac (2466790989388558334077925695825537860370053055286097818129784187667663058429629307911364369057199163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e82d0b64e6a1032b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P03AtanH2 = N3.frac (1224263104811565704730109979633848551649312546707552022400629104064956948613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_118d21f26760d665
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-223838404519255622209 : Int) * (1224263104811565704730109979633848551649312546707552022400629104064956948613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-274037100092811088324374800294831996070668035836131159048869367000724847010527365156841354546117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH2) = N3.frac (-274037100092811088324374800294831996070668035836131159048869367000724847010527365156841354546117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-274037100092811088324374800294831996070668035836131159048869367000724847010527365156841354546117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466790989388558334077925695825537860370053055286097818129784187667663058429629307911364369057199163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH2)) = N3.frac (2466790989388558334077925695825537860370053055286097818129784187667663058429629307911364369057199163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466790989388558334077925695825537860370053055286097818129784187667663058429629307911364369057199163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466790989388558334077925695825537860370053055286097818129784187667663058429629307911364369057199163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH2)) = q11EdgeS003G032082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P03AtanDown ^ 2) 1 4 q11EdgeS003G032082P03AtanH2 q11EdgeS003G032082P03AtanH1 q11EdgeS003G032082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9c625456f669cf46 : q11EdgeS003G032082P03AtanH0 = N3.frac (8946943665011791052234344518716824840899845805692370369597023693056851425697863830415212803653124617928371526375475665536773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanH0_exact : hsum (-q11EdgeS003G032082P03AtanDown ^ 2) 0 6 = q11EdgeS003G032082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14961230047 : Int) * (14961230047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P03AtanDown ^ 2) = (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) := pow_two q11EdgeS003G032082P03AtanDown
  have hBridge8 : (q11EdgeS003G032082P03AtanDown ^ 2) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P03AtanDown ^ 2)) = N3.frac (-223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P03AtanH0 = N3.frac (8946943665011791052234344518716824840899845805692370369597023693056851425697863830415212803653124617928371526375475665536773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c625456f669cf46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P03AtanH1 = N3.frac (2466790989388558334077925695825537860370053055286097818129784187667663058429629307911364369057199163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e82d0b64e6a1032b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-223838404519255622209 : Int) * (2466790989388558334077925695825537860370053055286097818129784187667663058429629307911364369057199163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-552162559347210923415412273611303652584766460889102361210977356492584590490908976508345462552967997032964510094399011067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH1) = N3.frac (-552162559347210923415412273611303652584766460889102361210977356492584590490908976508345462552967997032964510094399011067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-552162559347210923415412273611303652584766460889102361210977356492584590490908976508345462552967997032964510094399011067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946943665011791052234344518716824840899845805692370369597023693056851425697863830415212803653124617928371526375475665536773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH1)) = N3.frac (8946943665011791052234344518716824840899845805692370369597023693056851425697863830415212803653124617928371526375475665536773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946943665011791052234344518716824840899845805692370369597023693056851425697863830415212803653124617928371526375475665536773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946943665011791052234344518716824840899845805692370369597023693056851425697863830415212803653124617928371526375475665536773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P03AtanDown ^ 2)) * q11EdgeS003G032082P03AtanH1)) = q11EdgeS003G032082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P03AtanDown ^ 2) 0 5 q11EdgeS003G032082P03AtanH1 q11EdgeS003G032082P03AtanH0 q11EdgeS003G032082P03AtanH1_exact hBridge33
theorem q11EdgeS003G032082P03AtanP0_exact : (q11EdgeS003G032082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G032082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_df700f7f5a0a00be : q11EdgeS003G032082P03AtanP1 = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanP1_exact : (q11EdgeS003G032082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G032082P03AtanP1 = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df700f7f5a0a00be
  have hBridge2 : q11EdgeS003G032082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14961230047 : Int) * (14961230047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P03AtanDown ^ 2) = (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) := pow_two q11EdgeS003G032082P03AtanDown
  have hBridge10 : (q11EdgeS003G032082P03AtanDown ^ 2) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (223838404519255622209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P03AtanP0 * (q11EdgeS003G032082P03AtanDown ^ 2)) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223838404519255622209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (223838404519255622209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P03AtanP0 * (q11EdgeS003G032082P03AtanDown ^ 2)) = q11EdgeS003G032082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P03AtanDown ^ 2) 0 q11EdgeS003G032082P03AtanP0 q11EdgeS003G032082P03AtanP1 q11EdgeS003G032082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9c097fb72ebda649 : q11EdgeS003G032082P03AtanP2 = N3.frac (50103631337725915756205430067655734039681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanP2_exact : (q11EdgeS003G032082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G032082P03AtanP2 = N3.frac (50103631337725915756205430067655734039681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c097fb72ebda649
  have hBridge2 : q11EdgeS003G032082P03AtanP1 = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df700f7f5a0a00be
  have hBridge3 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14961230047 : Int) * (14961230047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P03AtanDown ^ 2) = (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) := pow_two q11EdgeS003G032082P03AtanDown
  have hBridge10 : (q11EdgeS003G032082P03AtanDown ^ 2) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223838404519255622209 : Int) * (223838404519255622209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (50103631337725915756205430067655734039681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P03AtanP1 * (q11EdgeS003G032082P03AtanDown ^ 2)) = N3.frac (50103631337725915756205430067655734039681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50103631337725915756205430067655734039681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (50103631337725915756205430067655734039681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P03AtanP1 * (q11EdgeS003G032082P03AtanDown ^ 2)) = q11EdgeS003G032082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P03AtanDown ^ 2) 1 q11EdgeS003G032082P03AtanP1 q11EdgeS003G032082P03AtanP2 q11EdgeS003G032082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_510088a92a06b1bf : q11EdgeS003G032082P03AtanP3 = N3.frac (11215116899257546237508697963570438871495682853905178750875329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanP3_exact : (q11EdgeS003G032082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G032082P03AtanP3 = N3.frac (11215116899257546237508697963570438871495682853905178750875329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_510088a92a06b1bf
  have hBridge2 : q11EdgeS003G032082P03AtanP2 = N3.frac (50103631337725915756205430067655734039681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c097fb72ebda649
  have hBridge3 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14961230047 : Int) * (14961230047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P03AtanDown ^ 2) = (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) := pow_two q11EdgeS003G032082P03AtanDown
  have hBridge10 : (q11EdgeS003G032082P03AtanDown ^ 2) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50103631337725915756205430067655734039681 : Int) * (223838404519255622209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11215116899257546237508697963570438871495682853905178750875329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P03AtanP2 * (q11EdgeS003G032082P03AtanDown ^ 2)) = N3.frac (11215116899257546237508697963570438871495682853905178750875329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11215116899257546237508697963570438871495682853905178750875329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11215116899257546237508697963570438871495682853905178750875329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P03AtanP2 * (q11EdgeS003G032082P03AtanDown ^ 2)) = q11EdgeS003G032082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P03AtanDown ^ 2) 2 q11EdgeS003G032082P03AtanP2 q11EdgeS003G032082P03AtanP3 q11EdgeS003G032082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c51d1cfcf7baec17 : q11EdgeS003G032082P03AtanP4 = N3.frac (2510373873226750438430799829979823033698374194325990973692513684108050363282581761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanP4_exact : (q11EdgeS003G032082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G032082P03AtanP4 = N3.frac (2510373873226750438430799829979823033698374194325990973692513684108050363282581761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c51d1cfcf7baec17
  have hBridge2 : q11EdgeS003G032082P03AtanP3 = N3.frac (11215116899257546237508697963570438871495682853905178750875329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_510088a92a06b1bf
  have hBridge3 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14961230047 : Int) * (14961230047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P03AtanDown ^ 2) = (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) := pow_two q11EdgeS003G032082P03AtanDown
  have hBridge10 : (q11EdgeS003G032082P03AtanDown ^ 2) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11215116899257546237508697963570438871495682853905178750875329 : Int) * (223838404519255622209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2510373873226750438430799829979823033698374194325990973692513684108050363282581761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P03AtanP3 * (q11EdgeS003G032082P03AtanDown ^ 2)) = N3.frac (2510373873226750438430799829979823033698374194325990973692513684108050363282581761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2510373873226750438430799829979823033698374194325990973692513684108050363282581761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2510373873226750438430799829979823033698374194325990973692513684108050363282581761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P03AtanP3 * (q11EdgeS003G032082P03AtanDown ^ 2)) = q11EdgeS003G032082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P03AtanDown ^ 2) 3 q11EdgeS003G032082P03AtanP3 q11EdgeS003G032082P03AtanP4 q11EdgeS003G032082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87c32618d4340ad7 : q11EdgeS003G032082P03AtanP5 = N3.frac (561918082529899895764224083836703451371186718331474941976189770224130100155565868953954923999969930049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanP5_exact : (q11EdgeS003G032082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G032082P03AtanP5 = N3.frac (561918082529899895764224083836703451371186718331474941976189770224130100155565868953954923999969930049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87c32618d4340ad7
  have hBridge2 : q11EdgeS003G032082P03AtanP4 = N3.frac (2510373873226750438430799829979823033698374194325990973692513684108050363282581761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c51d1cfcf7baec17
  have hBridge3 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14961230047 : Int) * (14961230047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P03AtanDown ^ 2) = (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) := pow_two q11EdgeS003G032082P03AtanDown
  have hBridge10 : (q11EdgeS003G032082P03AtanDown ^ 2) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2510373873226750438430799829979823033698374194325990973692513684108050363282581761 : Int) * (223838404519255622209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (561918082529899895764224083836703451371186718331474941976189770224130100155565868953954923999969930049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P03AtanP4 * (q11EdgeS003G032082P03AtanDown ^ 2)) = N3.frac (561918082529899895764224083836703451371186718331474941976189770224130100155565868953954923999969930049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (561918082529899895764224083836703451371186718331474941976189770224130100155565868953954923999969930049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (561918082529899895764224083836703451371186718331474941976189770224130100155565868953954923999969930049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P03AtanP4 * (q11EdgeS003G032082P03AtanDown ^ 2)) = q11EdgeS003G032082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P03AtanDown ^ 2) 4 q11EdgeS003G032082P03AtanP4 q11EdgeS003G032082P03AtanP5 q11EdgeS003G032082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3454a288054ed15d : q11EdgeS003G032082P03AtanP6 = N3.frac (125778847064012198522181662445906317390948477210478227619869771472634595107973432365570262654264185223103494920883700858241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanP6_exact : (q11EdgeS003G032082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G032082P03AtanP6 = N3.frac (125778847064012198522181662445906317390948477210478227619869771472634595107973432365570262654264185223103494920883700858241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3454a288054ed15d
  have hBridge2 : q11EdgeS003G032082P03AtanP5 = N3.frac (561918082529899895764224083836703451371186718331474941976189770224130100155565868953954923999969930049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87c32618d4340ad7
  have hBridge3 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14961230047 : Int) * (14961230047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223838404519255622209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P03AtanDown ^ 2) = (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanDown) := pow_two q11EdgeS003G032082P03AtanDown
  have hBridge10 : (q11EdgeS003G032082P03AtanDown ^ 2) = N3.frac (223838404519255622209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (561918082529899895764224083836703451371186718331474941976189770224130100155565868953954923999969930049 : Int) * (223838404519255622209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (125778847064012198522181662445906317390948477210478227619869771472634595107973432365570262654264185223103494920883700858241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P03AtanP5 * (q11EdgeS003G032082P03AtanDown ^ 2)) = N3.frac (125778847064012198522181662445906317390948477210478227619869771472634595107973432365570262654264185223103494920883700858241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125778847064012198522181662445906317390948477210478227619869771472634595107973432365570262654264185223103494920883700858241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (125778847064012198522181662445906317390948477210478227619869771472634595107973432365570262654264185223103494920883700858241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P03AtanP5 * (q11EdgeS003G032082P03AtanDown ^ 2)) = q11EdgeS003G032082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P03AtanDown ^ 2) 5 q11EdgeS003G032082P03AtanP5 q11EdgeS003G032082P03AtanP6 q11EdgeS003G032082P03AtanP5_exact hBridge19
def q11EdgeS003G032082P03AtanSeries : QI := ⟨((2103705822718039844420891741129149934299696802940881319408394421433301120191216314884076110341311607063783930343629960540247496755229864011122433006034315071273 : Rat) / (45045 * 2 ^ 520)), ((2103705822858659007869888652109157161356795728014786277013135770202383122627645163366582393690338882439165233644790619381564664658544449262789568840967953625303 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G032082P03AtanShifted : QI := ⟨((3812832467652547415174529752924409946611192775267254865107697466286839262758545648899299401247140512918616495066824796436263172782684690127492306337502699139685892267622034649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3812832467665957903661603815422558916420577945876588505690415653796761022802891738739379574362410621355510149157206025767305412949343457875557233990279500704338086968280191783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G032082P03AtanPositive : QI := ⟨((19348540510794539026311364812442839540508854868055338052197366672875856131381809913869226373337476730131166676840647068642923802510388637531546537988335443439146832763865820377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19348540510807949514872163814907329365585612103611471294685884180867782818147293433547251719882271121230418781585438474353396888020310376978916561301666948768842619227155698471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G032082P03AtanValue : QI := ⟨((180348953843 : Rat) / 137438953472), ((721395815373 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e27705953e514a76 : q11EdgeS003G032082P03AtanSeries.lo = N3.frac (2103705822718039844420891741129149934299696802940881319408394421433301120191216314884076110341311607063783930343629960540247496755229864011122433006034315071273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_606948edd6136a2f : q11EdgeS003G032082P03AtanSeries.hi = N3.frac (2103705822858659007869888652109157161356795728014786277013135770202383122627645163366582393690338882439165233644790619381564664658544449262789568840967953625303) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanSeries_exact : atser q11EdgeS003G032082P03AtanRatio = q11EdgeS003G032082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082P03AtanRatio q11EdgeS003G032082P03AtanDown q11EdgeS003G032082P03AtanUp q11EdgeS003G032082P03AtanH0 q11EdgeS003G032082P03AtanP6 q11EdgeS003G032082P03AtanSeries
    q11EdgeS003G032082P03AtanDown_exact q11EdgeS003G032082P03AtanUp_exact q11EdgeS003G032082P03AtanH0_exact q11EdgeS003G032082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P03AtanDown = N3.frac (14961230047) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082P03AtanUp = N3.frac (467538439) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G032082P03AtanH0 = N3.frac (8946943665011791052234344518716824840899845805692370369597023693056851425697863830415212803653124617928371526375475665536773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c625456f669cf46
  have hBridge7 : q11EdgeS003G032082P03AtanP6 = N3.frac (125778847064012198522181662445906317390948477210478227619869771472634595107973432365570262654264185223103494920883700858241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3454a288054ed15d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14961230047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14961230047 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G032082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14961230047 : Int) * (8946943665011791052234344518716824840899845805692370369597023693056851425697863830415212803653124617928371526375475665536773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (133857282389790710899974221698775913694106767585791615212267486158333070829365668283322594283914239399185346974188019531146090591018331 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanH0) = N3.frac (133857282389790710899974221698775913694106767585791615212267486158333070829365668283322594283914239399185346974188019531146090591018331) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14961230047 : Int) * (125778847064012198522181662445906317390948477210478227619869771472634595107973432365570262654264185223103494920883700858241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1881806265971117036904593284178105107896577003070301602305700919183404142581091325585492101912659300635869406801037113072874936767327 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanP6) = N3.frac (1881806265971117036904593284178105107896577003070301602305700919183404142581091325585492101912659300635869406801037113072874936767327) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1881806265971117036904593284178105107896577003070301602305700919183404142581091325585492101912659300635869406801037113072874936767327 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1881806265971117036904593284178105107896577003070301602305700919183404142581091325585492101912659300635869406801037113072874936767327 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanP6) / (13 : Rat)) = N3.frac (1881806265971117036904593284178105107896577003070301602305700919183404142581091325585492101912659300635869406801037113072874936767327) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((133857282389790710899974221698775913694106767585791615212267486158333070829365668283322594283914239399185346974188019531146090591018331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1881806265971117036904593284178105107896577003070301602305700919183404142581091325585492101912659300635869406801037113072874936767327 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2103705822718039844420891741129149934299696802940881319408394421433301120191216314884076110341311607063783930343629960540247496755229864011122433006034315071273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanH0) - ((q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanP6) / (13 : Rat))) = N3.frac (2103705822718039844420891741129149934299696802940881319408394421433301120191216314884076110341311607063783930343629960540247496755229864011122433006034315071273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((133857282389790710899974221698775913694106767585791615212267486158333070829365668283322594283914239399185346974188019531146090591018331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1881806265971117036904593284178105107896577003070301602305700919183404142581091325585492101912659300635869406801037113072874936767327 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2103705822718039844420904782046573114140762551772340673676792144711932397381320293391446051332019694026670237803896215269200903330218995198316028029346112647383 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanH0) + ((q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanP6) / (13 : Rat))) = N3.frac (2103705822718039844420904782046573114140762551772340673676792144711932397381320293391446051332019694026670237803896215269200903330218995198316028029346112647383) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((467538439 : Int) * 1099511627776 - (14961230047 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G032082P03AtanUp - q11EdgeS003G032082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2103705822718039844420904782046573114140762551772340673676792144711932397381320293391446051332019694026670237803896215269200903330218995198316028029346112647383 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2103705822858659007869888652109157161356795728014786277013135770202383122627645163366582393690338882439165233644790619381564664658544449262789568840967953625303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanH0) + ((q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P03AtanUp - q11EdgeS003G032082P03AtanDown)) = N3.frac (2103705822858659007869888652109157161356795728014786277013135770202383122627645163366582393690338882439165233644790619381564664658544449262789568840967953625303) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G032082P03AtanSeries.lo = N3.frac (2103705822718039844420891741129149934299696802940881319408394421433301120191216314884076110341311607063783930343629960540247496755229864011122433006034315071273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e27705953e514a76
  have hBridge52 : q11EdgeS003G032082P03AtanSeries.hi = N3.frac (2103705822858659007869888652109157161356795728014786277013135770202383122627645163366582393690338882439165233644790619381564664658544449262789568840967953625303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_606948edd6136a2f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2103705822718039844420891741129149934299696802940881319408394421433301120191216314884076110341311607063783930343629960540247496755229864011122433006034315071273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2103705822718039844420891741129149934299696802940881319408394421433301120191216314884076110341311607063783930343629960540247496755229864011122433006034315071273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanH0) - ((q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanP6) / (13 : Rat))) = q11EdgeS003G032082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2103705822858659007869888652109157161356795728014786277013135770202383122627645163366582393690338882439165233644790619381564664658544449262789568840967953625303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2103705822858659007869888652109157161356795728014786277013135770202383122627645163366582393690338882439165233644790619381564664658544449262789568840967953625303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanH0) + ((q11EdgeS003G032082P03AtanDown * q11EdgeS003G032082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P03AtanUp - q11EdgeS003G032082P03AtanDown)) = q11EdgeS003G032082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_749c78acfb6e981a : q11EdgeS003G032082P03AtanShifted.lo = N3.frac (3812832467652547415174529752924409946611192775267254865107697466286839262758545648899299401247140512918616495066824796436263172782684690127492306337502699139685892267622034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9e2596e1bde5739 : q11EdgeS003G032082P03AtanShifted.hi = N3.frac (3812832467665957903661603815422558916420577945876588505690415653796761022802891738739379574362410621355510149157206025767305412949343457875557233990279500704338086968280191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanShifted_exact : atanS q11EdgeS003G032082P03AtanReduced = q11EdgeS003G032082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082P03AtanReduced q11EdgeS003G032082P03AtanRatio q11EdgeS003G032082P03AtanIndex q11EdgeS003G032082P03AtanSeries q11EdgeS003G032082P03AtanShifted
    q11EdgeS003G032082P03AtanIndex_exact q11EdgeS003G032082P03AtanRatio_exact q11EdgeS003G032082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G032082P03AtanSeries.lo = N3.frac (2103705822718039844420891741129149934299696802940881319408394421433301120191216314884076110341311607063783930343629960540247496755229864011122433006034315071273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e27705953e514a76
  have hBridge9 : q11EdgeS003G032082P03AtanSeries.hi = N3.frac (2103705822858659007869888652109157161356795728014786277013135770202383122627645163366582393690338882439165233644790619381564664658544449262789568840967953625303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_606948edd6136a2f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2103705822718039844420891741129149934299696802940881319408394421433301120191216314884076110341311607063783930343629960540247496755229864011122433006034315071273 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3812832467652547415174529752924409946611192775267254865107697466286839262758545648899299401247140512918616495066824796436263172782684690127492306337502699139685892267622034649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G032082P03AtanSeries.lo) = N3.frac (3812832467652547415174529752924409946611192775267254865107697466286839262758545648899299401247140512918616495066824796436263172782684690127492306337502699139685892267622034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2103705822858659007869888652109157161356795728014786277013135770202383122627645163366582393690338882439165233644790619381564664658544449262789568840967953625303 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3812832467665957903661603815422558916420577945876588505690415653796761022802891738739379574362410621355510149157206025767305412949343457875557233990279500704338086968280191783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G032082P03AtanSeries.hi) = N3.frac (3812832467665957903661603815422558916420577945876588505690415653796761022802891738739379574362410621355510149157206025767305412949343457875557233990279500704338086968280191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G032082P03AtanShifted.lo = N3.frac (3812832467652547415174529752924409946611192775267254865107697466286839262758545648899299401247140512918616495066824796436263172782684690127492306337502699139685892267622034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_749c78acfb6e981a
  have hBridge21 : q11EdgeS003G032082P03AtanShifted.hi = N3.frac (3812832467665957903661603815422558916420577945876588505690415653796761022802891738739379574362410621355510149157206025767305412949343457875557233990279500704338086968280191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9e2596e1bde5739
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3812832467652547415174529752924409946611192775267254865107697466286839262758545648899299401247140512918616495066824796436263172782684690127492306337502699139685892267622034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3812832467652547415174529752924409946611192775267254865107697466286839262758545648899299401247140512918616495066824796436263172782684690127492306337502699139685892267622034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G032082P03AtanSeries.lo) = q11EdgeS003G032082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3812832467665957903661603815422558916420577945876588505690415653796761022802891738739379574362410621355510149157206025767305412949343457875557233990279500704338086968280191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3812832467665957903661603815422558916420577945876588505690415653796761022802891738739379574362410621355510149157206025767305412949343457875557233990279500704338086968280191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G032082P03AtanSeries.hi) = q11EdgeS003G032082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G032082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7c06f1e64759a150 : q11EdgeS003G032082P03AtanPositive.lo = N3.frac (19348540510794539026311364812442839540508854868055338052197366672875856131381809913869226373337476730131166676840647068642923802510388637531546537988335443439146832763865820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_032b71dc35a5b507 : q11EdgeS003G032082P03AtanPositive.hi = N3.frac (19348540510807949514872163814907329365585612103611471294685884180867782818147293433547251719882271121230418781585438474353396888020310376978916561301666948768842619227155698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P03AtanPositive_exact : atanP q11EdgeS003G032082P03AtanMagnitude = q11EdgeS003G032082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082P03AtanMagnitude q11EdgeS003G032082P03AtanReduced q11EdgeS003G032082P03AtanShifted q11EdgeS003G032082P03AtanPositive
    q11EdgeS003G032082P03AtanReduced_exact q11EdgeS003G032082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P03AtanMagnitude = N3.frac (546792581925518742639) (144630441706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144630441706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144630441706249999999 rfl
  have hInt7 : (1 : Int) * 144630441706250000000 < (546792581925518742639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402162140219268742638 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS003G032082P03AtanShifted.lo = N3.frac (3812832467652547415174529752924409946611192775267254865107697466286839262758545648899299401247140512918616495066824796436263172782684690127492306337502699139685892267622034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_749c78acfb6e981a
  have hBridge24 : q11EdgeS003G032082P03AtanShifted.hi = N3.frac (3812832467665957903661603815422558916420577945876588505690415653796761022802891738739379574362410621355510149157206025767305412949343457875557233990279500704338086968280191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9e2596e1bde5739
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3812832467665957903661603815422558916420577945876588505690415653796761022802891738739379574362410621355510149157206025767305412949343457875557233990279500704338086968280191783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19348540510794539026311364812442839540508854868055338052197366672875856131381809913869226373337476730131166676840647068642923802510388637531546537988335443439146832763865820377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P03AtanShifted.hi) = N3.frac (19348540510794539026311364812442839540508854868055338052197366672875856131381809913869226373337476730131166676840647068642923802510388637531546537988335443439146832763865820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3812832467652547415174529752924409946611192775267254865107697466286839262758545648899299401247140512918616495066824796436263172782684690127492306337502699139685892267622034649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19348540510807949514872163814907329365585612103611471294685884180867782818147293433547251719882271121230418781585438474353396888020310376978916561301666948768842619227155698471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P03AtanShifted.lo) = N3.frac (19348540510807949514872163814907329365585612103611471294685884180867782818147293433547251719882271121230418781585438474353396888020310376978916561301666948768842619227155698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082P03AtanPositive.lo = N3.frac (19348540510794539026311364812442839540508854868055338052197366672875856131381809913869226373337476730131166676840647068642923802510388637531546537988335443439146832763865820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c06f1e64759a150
  have hBridge46 : q11EdgeS003G032082P03AtanPositive.hi = N3.frac (19348540510807949514872163814907329365585612103611471294685884180867782818147293433547251719882271121230418781585438474353396888020310376978916561301666948768842619227155698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_032b71dc35a5b507
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19348540510794539026311364812442839540508854868055338052197366672875856131381809913869226373337476730131166676840647068642923802510388637531546537988335443439146832763865820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19348540510794539026311364812442839540508854868055338052197366672875856131381809913869226373337476730131166676840647068642923802510388637531546537988335443439146832763865820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P03AtanShifted.hi) = q11EdgeS003G032082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19348540510807949514872163814907329365585612103611471294685884180867782818147293433547251719882271121230418781585438474353396888020310376978916561301666948768842619227155698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19348540510807949514872163814907329365585612103611471294685884180867782818147293433547251719882271121230418781585438474353396888020310376978916561301666948768842619227155698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P03AtanShifted.lo) = q11EdgeS003G032082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082P03AtanValue_exact : atanI q11EdgeS003G032082P03AtanArgument = q11EdgeS003G032082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082P03AtanArgument q11EdgeS003G032082P03AtanMagnitude q11EdgeS003G032082P03AtanPositive q11EdgeS003G032082P03AtanValue
    q11EdgeS003G032082P03AtanMagnitude_exact q11EdgeS003G032082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P03AtanArgument = N3.frac (546792581925518742639) (144630441706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144630441706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144630441706249999999 rfl
  have hInt7 : (0 : Int) * 144630441706250000000 ≤ (546792581925518742639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546792581925518742639 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P03AtanPositive.lo = N3.frac (19348540510794539026311364812442839540508854868055338052197366672875856131381809913869226373337476730131166676840647068642923802510388637531546537988335443439146832763865820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c06f1e64759a150
  have hBridge10 : q11EdgeS003G032082P03AtanPositive.hi = N3.frac (19348540510807949514872163814907329365585612103611471294685884180867782818147293433547251719882271121230418781585438474353396888020310376978916561301666948768842619227155698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_032b71dc35a5b507
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1442791630744 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19348540510794539026311364812442839540508854868055338052197366672875856131381809913869226373337476730131166676840647068642923802510388637531546537988335443439146832763865820377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5497495558482073940459994652824533509472779291061218029305797695756146841176455192975654541501128566860140990320001466005181845269504243366914920178074844872957197164899991552 rfl
  have hInt13 : (19348540510794539026311364812442839540508854868055338052197366672875856131381809913869226373337476730131166676840647068642923802510388637531546537988335443439146832763865820377 : Int) * 1099511627776 < ((1442791630744 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9247492434786097113014418336535386871687084805339767314921688271832887844728401339496035589380906709026028078332592873855837286841436509641803432348269347127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G032082P03AtanPositive.lo) = N3.frac (1442791630744) 1099511627776 := root129_rdn_cert (1442791630744 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1442791630746 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19348540510807949514872163814907329365585612103611471294685884180867782818147293433547251719882271121230418781585438474353396888020310376978916561301666948768842619227155698471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5497495671969441629873824870999465338222841263555042886356712160138373248158974857357342667392540955113623471964891146195453451305728505786388874209964378013317128443444330495 rfl
  have hInt17 : (19348540510807949514872163814907329365585612103611471294685884180867782818147293433547251719882271121230418781585438474353396888020310376978916561301666948768842619227155698471 : Int) * 1099511627776 ≤ (1442791630746 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9247492321298729423600588118360455042937022832845942457870773807450661437745881675114347463489494320772545596687703193665565680805212247222329478316379813986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G032082P03AtanPositive.hi) = N3.frac (1442791630746) 1099511627776 := root129_rup_cert (1442791630746 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082P03AtanValue.lo = N3.frac (180348953843) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G032082P03AtanValue.hi = N3.frac (721395815373) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1442791630744 : Int) * 137438953472 = (180348953843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082P03AtanPositive.lo) = q11EdgeS003G032082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1442791630746 : Int) * 549755813888 = (721395815373 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082P03AtanPositive.hi) = q11EdgeS003G032082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082P03 : EV := ⟨⟨((-184220577311 : Rat) / 1099511627776), ((-359805815 : Rat) / 2147483648)⟩, ⟨((1216595970977 : Rat) / 2199023255552), ((1216595971011 : Rat) / 2199023255552)⟩, ⟨((180348953843 : Rat) / 137438953472), ((721395815373 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G032082P03AtU_exact : edge q11EdgeS003G032082P03U q11EdgeS003G032082Y = q11EdgeS003G032082P03 := by
  refine q11Edge082_exact q11EdgeS003G032082P03U q11EdgeS003G032082Y q11EdgeS003G032082P03LogArgument q11EdgeS003G032082P03AtanArgument q11EdgeS003G032082P03LogValue q11EdgeS003G032082P03AtanValue q11EdgeS003G032082P03
    q11EdgeS003G032082P03LogArgument_exact q11EdgeS003G032082P03AtanArgument_exact q11EdgeS003G032082P03LogValue_exact q11EdgeS003G032082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P03U = N3.frac (546792581925518742639) (325264342201343211250) := rfl
  have hBridge5 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (325264342201343211250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325264342201343211249 rfl
  have hInt18 : (0 : Int) * 325264342201343211250 ≤ (546792581925518742639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546792581925518742639 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082P03LogValue.lo = N3.frac (1216595970977) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G032082P03LogValue.hi = N3.frac (1216595971011) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1216595970977 : Int) * (2199023255552 : Int) = (1216595970977 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.lo) = N3.frac (1216595970977) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1216595971011 : Int) * (2199023255552 : Int) = (1216595971011 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.hi) = N3.frac (1216595971011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082P03AtanValue.lo = N3.frac (180348953843) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G032082P03AtanValue.hi = N3.frac (721395815373) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1216595970977 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-982427284575 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.lo) - (1 : Rat)) = N3.frac (-982427284575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (325264342201343211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (28610554108103101226810762854400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (546792581925518742639 : Int) * (-982427284575 : Int) * (28610554108103101226810762854400 : Int) = (-21487358059473624129164041579737 : Int) * 325264342201343211250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.lo) - (1 : Rat))) = N3.frac (-21487358059473624129164041579737) (28610554108103101226810762854400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (558799884923888695836147712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (180348953843 : Int) * (558799884923888695836147712 : Int) = (326049360694664792682734375 : Int) * 260211473761074569 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082P03AtanValue.lo) = N3.frac (326049360694664792682734375) (558799884923888695836147712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (28610554108103101226810762854400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (558799884923888695836147712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (28610554108103101226810762854400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-21487358059473624129164041579737 : Int) * 558799884923888695836147712 + (326049360694664792682734375 : Int) * 28610554108103101226810762854400) * (28610554108103101226810762854400 : Int) = (-4793630791906786743808041579737 : Int) * 28610554108103101226810762854400 * 558799884923888695836147712 := rfl
  have hBridge57 : ((q11EdgeS003G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P03AtanValue.lo)) = N3.frac (-4793630791906786743808041579737) (28610554108103101226810762854400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1216595971011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-982427284541 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.hi) - (1 : Rat)) = N3.frac (-982427284541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (325264342201343211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (546792581925518742639 : Int) * (-982427284541 : Int) * (715263852702577530670269071360000 : Int) = (-537183951468249655443633402243699 : Int) * 325264342201343211250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.hi) - (1 : Rat))) = N3.frac (-537183951468249655443633402243699) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (721395815373 : Int) * (2235199539695554783344590848 : Int) = (1304197442780467051252265625 : Int) * 260211473761074569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082P03AtanValue.hi) = N3.frac (1304197442780467051252265625) (2235199539695554783344590848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-537183951468249655443633402243699 : Int) * 2235199539695554783344590848 + (1304197442780467051252265625 : Int) * 715263852702577530670269071360000) * (715263852702577530670269071360000 : Int) = (-119840769778500199042908402243699 : Int) * 715263852702577530670269071360000 * 2235199539695554783344590848 := rfl
  have hBridge77 : ((q11EdgeS003G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P03AtanValue.hi)) = N3.frac (-119840769778500199042908402243699) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (28610554108103101226810762854400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-184220577311 : Int) * 28610554108103101226810762854400 ≤ (-4793630791906786743808041579737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15768991566472598170562868543488 rfl
  have hInt80 : (-4793630791906786743808041579737 : Int) * 1099511627776 < ((-184220577311 : Int)+1) * 28610554108103101226810762854400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12841562541630503056247894310911 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P03AtanValue.lo))) = N3.frac (-184220577311) 1099511627776 := root129_rdn_cert (-184220577311 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (715263852702577530670269071360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-184220577280 : Int)-1) * 715263852702577530670269071360000 < (-119840769778500199042908402243699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13363879128236569302125642776575 rfl
  have hInt84 : (-119840769778500199042908402243699 : Int) * 1099511627776 ≤ (-184220577280 : Int) * 715263852702577530670269071360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 701899973574340961368143428583424 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P03AtanValue.hi))) = N3.frac (-184220577280) 1099511627776 := root129_rup_cert (-184220577280 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082P03.g.lo = N3.frac (-184220577311) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-184220577311 : Int) * 1099511627776 = (-184220577311 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P03AtanValue.lo))) = q11EdgeS003G032082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082P03.g.hi = N3.frac (-359805815) (2147483648) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-184220577280 : Int) * 2147483648 = (-359805815 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P03AtanValue.hi))) = q11EdgeS003G032082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082P03.l.lo = N3.frac (1216595970977) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1216595970977 : Int) * 2199023255552 = (1216595970977 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.lo) = q11EdgeS003G032082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082P03.l.hi = N3.frac (1216595971011) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1216595971011 : Int) * 2199023255552 = (1216595971011 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P03LogValue.hi) = q11EdgeS003G032082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082P03.a.lo = N3.frac (180348953843) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (180348953843 : Int) * 137438953472 = (180348953843 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G032082P03AtanValue.lo = q11EdgeS003G032082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082P03.a.hi = N3.frac (721395815373) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (721395815373 : Int) * 549755813888 = (721395815373 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G032082P03AtanValue.hi = q11EdgeS003G032082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082P03_exact : edge (q11EdgeS003G032082X - pinnedEdge 3) q11EdgeS003G032082Y = q11EdgeS003G032082P03 := by
  rw [q11EdgeS003G032082P03U_exact]
  exact q11EdgeS003G032082P03AtU_exact

end Li2Lean.P0.Q11Data
end
