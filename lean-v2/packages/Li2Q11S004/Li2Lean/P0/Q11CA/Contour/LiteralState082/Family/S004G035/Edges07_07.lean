/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G035.Coordinates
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
def q11EdgeS004G035082P07U : Rat := ((81630438866399963 : Rat) / 131773470736825625)
def q11EdgeS004G035082P07LogArgument : Rat := ((24135610313777630041874999511401369 : Rat) / 17364247590029039325249501656640625)
def q11EdgeS004G035082P07AtanArgument : Rat := ((81630438866399963 : Rat) / 132182002421875000)
theorem q11EdgeS004G035082P07U_exact : q11EdgeS004G035082X - pinnedEdge 7 = q11EdgeS004G035082P07U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131773470736825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 32 - (36 : Int) * 1054187765894605000) * (131773470736825625 : Int) = (81630438866399963 : Int) * 1054187765894605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G035082X - pinnedEdge 7) = N3.frac (81630438866399963) (131773470736825625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082P07U = N3.frac (81630438866399963) (131773470736825625) := rfl
  have hInt9 : (131773470736825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (131773470736825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (81630438866399963 : Int) * 131773470736825625 = (81630438866399963 : Int) * 131773470736825625 := rfl
  have hBridge12 : (q11EdgeS004G035082X - pinnedEdge 7) = q11EdgeS004G035082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082P07LogArgument_exact : q11EdgeS004G035082P07U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082P07LogArgument := by
  have hBridge1 : q11EdgeS004G035082P07U = N3.frac (81630438866399963) (131773470736825625) := rfl
  have hInt2 : (131773470736825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (131773470736825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17364247590029039325249501656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81630438866399963 : Int) * (81630438866399963 : Int) * (17364247590029039325249501656640625 : Int) = (6663528549521061676396483886401369 : Int) * 131773470736825625 * 131773470736825625 := rfl
  have hBridge6 : (q11EdgeS004G035082P07U * q11EdgeS004G035082P07U) = N3.frac (6663528549521061676396483886401369) (17364247590029039325249501656640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07U ^ 2) = (q11EdgeS004G035082P07U * q11EdgeS004G035082P07U) := pow_two q11EdgeS004G035082P07U
  have hBridge8 : (q11EdgeS004G035082P07U ^ 2) = N3.frac (6663528549521061676396483886401369) (17364247590029039325249501656640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt10 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211491203875000 : Int) * (211491203875000 : Int) * (44452473830474340672638724241 : Int) = (44728529316496815015625000000 : Int) * 210837553178921 * 210837553178921 := rfl
  have hBridge14 : (q11EdgeS004G035082Y * q11EdgeS004G035082Y) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G035082Y ^ 2) = (q11EdgeS004G035082Y * q11EdgeS004G035082Y) := pow_two q11EdgeS004G035082Y
  have hBridge16 : (q11EdgeS004G035082Y ^ 2) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := hBridge15.trans hBridge14
  have hInt17 : (17364247590029039325249501656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17364247590029039325249501656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6663528549521061676396483886401369 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 17364247590029039325249501656640625) * (17364247590029039325249501656640625 : Int) = (24135610313777630041874999511401369 : Int) * 17364247590029039325249501656640625 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082P07U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (24135610313777630041874999511401369) (17364247590029039325249501656640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082P07LogArgument = N3.frac (24135610313777630041874999511401369) (17364247590029039325249501656640625) := rfl
  have hInt23 : (17364247590029039325249501656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17364247590029039325249501656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24135610313777630041874999511401369 : Int) * 17364247590029039325249501656640625 = (24135610313777630041874999511401369 : Int) * 17364247590029039325249501656640625 := rfl
  have hBridge26 : ((q11EdgeS004G035082P07U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082P07AtanArgument_exact : q11EdgeS004G035082P07U / q11EdgeS004G035082Y = q11EdgeS004G035082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G035082P07U = N3.frac (81630438866399963) (131773470736825625) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (131773470736825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (132182002421875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81630438866399963 : Int) * 210837553178921 * (132182002421875000 : Int) = (81630438866399963 : Int) * 131773470736825625 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082P07U / q11EdgeS004G035082Y) = N3.frac (81630438866399963) (132182002421875000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082P07AtanArgument = N3.frac (81630438866399963) (132182002421875000) := rfl
  have hInt10 : (132182002421875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (132182002421875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81630438866399963 : Int) * 132182002421875000 = (81630438866399963 : Int) * 132182002421875000 := rfl
  have hBridge13 : (q11EdgeS004G035082P07U / q11EdgeS004G035082Y) = q11EdgeS004G035082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082P07LogK : Int := 1
def q11EdgeS004G035082P07LogDown : Rat := ((764138614295 : Rat) / 1099511627776)
def q11EdgeS004G035082P07LogUp : Rat := ((95517326787 : Rat) / 137438953472)
def q11EdgeS004G035082P07LogY : Rat := ((-335373013481 : Rat) / 1863650242071)
theorem q11EdgeS004G035082P07LogK_exact : logRed q11EdgeS004G035082P07LogArgument = q11EdgeS004G035082P07LogK := by
  have hBridge1 : q11EdgeS004G035082P07LogArgument = N3.frac (24135610313777630041874999511401369) (17364247590029039325249501656640625) := rfl
  have hInt2 : (17364247590029039325249501656640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5444272652503925406586565144800646 : Int) * 24135610313777630041874999511401369 + (7567321446063963165259104749916167 : Int) * 17364247590029039325249501656640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082P07LogArgument.num = (24135610313777630041874999511401369 : Int) ∧ q11EdgeS004G035082P07LogArgument.den = (17364247590029039325249501656640625 : Nat) := N3.canonical hInt2 (-5444272652503925406586565144800646) (7567321446063963165259104749916167) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 114 ≤ 24135610313777630041874999511401369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24135610313777630041874999511401369 : Nat) < 2 ^ (114 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24135610313777630041874999511401369 = 114 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 113 ≤ 17364247590029039325249501656640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (17364247590029039325249501656640625 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 17364247590029039325249501656640625 = 113 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (17364247590029039325249501656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34728495180058078650499003313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24135610313777630041874999511401369 : Int) * 1 * (34728495180058078650499003313281250 : Int) = (24135610313777630041874999511401369 : Int) * 17364247590029039325249501656640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082P07LogArgument / pow2z (1 : Int)) = N3.frac (24135610313777630041874999511401369) (34728495180058078650499003313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (34728495180058078650499003313281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34728495180058078650499003313281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24135610313777630041874999511401369 : Int) * 3 ≤ (4 : Int) * 34728495180058078650499003313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66507149778899424476371014718920893 rfl
  have hBridge42 : (q11EdgeS004G035082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (34728495180058078650499003313281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34728495180058078650499003313281249 rfl
  have hInt45 : (2 : Int) * 34728495180058078650499003313281250 ≤ (24135610313777630041874999511401369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2949840581216732824626991907641607 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G035082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (114 : Int) - 113 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G035082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24135610313777630041874999511401369 : Int) - (Nat.log2 17364247590029039325249501656640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G035082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G035082P07LogDown_exact : rdn (q11EdgeS004G035082P07LogArgument / pow2z q11EdgeS004G035082P07LogK) = q11EdgeS004G035082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G035082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P07LogArgument = N3.frac (24135610313777630041874999511401369) (17364247590029039325249501656640625) := rfl
  have hInt10 : (17364247590029039325249501656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34728495180058078650499003313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24135610313777630041874999511401369 : Int) * 1 * (34728495180058078650499003313281250 : Int) = (24135610313777630041874999511401369 : Int) * 17364247590029039325249501656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P07LogArgument / pow2z q11EdgeS004G035082P07LogK) = N3.frac (24135610313777630041874999511401369) (34728495180058078650499003313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34728495180058078650499003313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (764138614295 : Int) * 34728495180058078650499003313281250 ≤ (24135610313777630041874999511401369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28689389425067753810775755459356594 rfl
  have hInt18 : (24135610313777630041874999511401369 : Int) * 1099511627776 < ((764138614295 : Int)+1) * 34728495180058078650499003313281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6039105754990324839723247853924655 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082P07LogArgument / pow2z q11EdgeS004G035082P07LogK)) = N3.frac (764138614295) 1099511627776 := root129_rdn_cert (764138614295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P07LogDown = N3.frac (764138614295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (764138614295 : Int) * 1099511627776 = (764138614295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082P07LogArgument / pow2z q11EdgeS004G035082P07LogK)) = q11EdgeS004G035082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P07LogUp_exact : rup (q11EdgeS004G035082P07LogArgument / pow2z q11EdgeS004G035082P07LogK) = q11EdgeS004G035082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G035082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P07LogArgument = N3.frac (24135610313777630041874999511401369) (17364247590029039325249501656640625) := rfl
  have hInt10 : (17364247590029039325249501656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34728495180058078650499003313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24135610313777630041874999511401369 : Int) * 1 * (34728495180058078650499003313281250 : Int) = (24135610313777630041874999511401369 : Int) * 17364247590029039325249501656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P07LogArgument / pow2z q11EdgeS004G035082P07LogK) = N3.frac (24135610313777630041874999511401369) (34728495180058078650499003313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34728495180058078650499003313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((764138614296 : Int)-1) * 34728495180058078650499003313281250 < (24135610313777630041874999511401369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28689389425067753810775755459356593 rfl
  have hInt18 : (24135610313777630041874999511401369 : Int) * 1099511627776 ≤ (764138614296 : Int) * 34728495180058078650499003313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6039105754990324839723247853924656 rfl
  have hBridge19 : (rup (q11EdgeS004G035082P07LogArgument / pow2z q11EdgeS004G035082P07LogK)) = N3.frac (764138614296) 1099511627776 := root129_rup_cert (764138614296 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P07LogUp = N3.frac (95517326787) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (764138614296 : Int) * 137438953472 = (95517326787 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082P07LogArgument / pow2z q11EdgeS004G035082P07LogK)) = q11EdgeS004G035082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P07LogY_exact : logCoordinate q11EdgeS004G035082P07LogDown = q11EdgeS004G035082P07LogY := by
  have hBridge1 : q11EdgeS004G035082P07LogDown = N3.frac (764138614295) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((764138614295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-335373013481 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082P07LogDown - (1 : Rat)) = N3.frac (-335373013481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((764138614295 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1863650242071 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082P07LogDown + (1 : Rat)) = N3.frac (1863650242071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-335373013481 : Int) * 1099511627776 * (1863650242071 : Int) = (-335373013481 : Int) * 1099511627776 * (1863650242071 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082P07LogDown - (1 : Rat)) / (q11EdgeS004G035082P07LogDown + (1 : Rat))) = N3.frac (-335373013481) (1863650242071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082P07LogDown = ((q11EdgeS004G035082P07LogDown - (1 : Rat)) / (q11EdgeS004G035082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082P07LogDown = N3.frac (-335373013481) (1863650242071) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt23 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-335373013481 : Int) * 1863650242071 = (-335373013481 : Int) * 1863650242071 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082P07LogDown = q11EdgeS004G035082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082P07LogH0 : Rat := ((17884108635269291380492969131922714268540659738710094937792047009790542600410504650513194892352034866617054555343740791001572 : Rat) / 17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035)
def q11EdgeS004G035082P07LogH1 : Rat := ((1731473980111094486757476968102848436038146518842927274673333113871813704104977618172445071088180417 : Rat) / 5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635)
def q11EdgeS004G035082P07LogH2 : Rat := ((300240753232696875315170956651718502530681190868080765789851395299515621152 : Rat) / 1466406931195091978674142864388185151268630863686812875853608441354727757235)
def q11EdgeS004G035082P07LogH3 : Rat := ((12374951579180625904747076767838654530925103535781 : Rat) / 84441449611482536693513693107556495328440790817767)
def q11EdgeS004G035082P07LogH4 : Rat := ((396135252485113221734300 : Rat) / 3473192224771296898369041)
def q11EdgeS004G035082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P07LogP1 : Rat := ((112475058171327007737361 : Rat) / 3473192224771296898369041)
def q11EdgeS004G035082P07LogP2 : Rat := ((12650638710643394293805198064113755960755244321 : Rat) / 12063064230211790956216241872508070761205827259681)
def q11EdgeS004G035082P07LogP3 : Rat := ((1422881324884057066773568091959929505525090394846234296049124954776881 : Rat) / 41897340891288342247832653268233861464818024676766082167245955467277935921)
def q11EdgeS004G035082P07LogP4 : Rat := ((160038659787229161618424259875490175529266290583842384406654225934839737774110200304402751041 : Rat) / 145517518622215188716384142363695647653479962363522241086738760516348367871627705435309789808221761)
def q11EdgeS004G035082P07LogP5 : Rat := ((18000357569229812315967137800677816611865261848247671839154049219294347548640671664671823669875519043075381197342801 : Rat) / 505410314246690197876111684189789309573302412954068788375343724239585742462344310087343526433815812162452083296013344901201)
def q11EdgeS004G035082P07LogP6 : Rat := ((2024591264703809556106218847096481531593446401818195622946961509481186679268373470557412515826187343075617311807932721403382603380492088161 : Rat) / 1755387173760822220782526901052283897839860968465042476267974785087633087622065985909340306989031706988599681039225624767177549421568508590182118241)
theorem q11EdgeS004G035082P07LogH6_exact : hsum (q11EdgeS004G035082P07LogY ^ 2) 6 0 = q11EdgeS004G035082P07LogH6 := by
  have hBridge1 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt2 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge6 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge8 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082P07LogH5_exact : hsum (q11EdgeS004G035082P07LogY ^ 2) 5 1 = q11EdgeS004G035082P07LogH5 := by
  have hBridge1 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt2 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge6 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge8 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112475058171327007737361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3473192224771296898369041 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH6)) = q11EdgeS004G035082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P07LogY ^ 2) 5 0 q11EdgeS004G035082P07LogH6 q11EdgeS004G035082P07LogH5 q11EdgeS004G035082P07LogH6_exact hBridge32
theorem q11EdgeS004G035082P07LogH4_exact : hsum (q11EdgeS004G035082P07LogY ^ 2) 4 2 = q11EdgeS004G035082P07LogH4 := by
  have hBridge1 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt2 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge6 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge8 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P07LogH4 = N3.frac (396135252485113221734300) (3473192224771296898369041) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112475058171327007737361 : Int) * (1 : Int) * (3473192224771296898369041 : Int) = (10225005288302455248851 : Int) * 3473192224771296898369041 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH5) = N3.frac (10225005288302455248851) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3473192224771296898369041 + (10225005288302455248851 : Int) * 9) * (3473192224771296898369041 : Int) = (396135252485113221734300 : Int) * 9 * 3473192224771296898369041 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH5)) = N3.frac (396135252485113221734300) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (396135252485113221734300 : Int) * 3473192224771296898369041 = (396135252485113221734300 : Int) * 3473192224771296898369041 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH5)) = q11EdgeS004G035082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P07LogY ^ 2) 4 1 q11EdgeS004G035082P07LogH5 q11EdgeS004G035082P07LogH4 q11EdgeS004G035082P07LogH5_exact hBridge32
theorem q11EdgeS004G035082P07LogH3_exact : hsum (q11EdgeS004G035082P07LogY ^ 2) 3 3 = q11EdgeS004G035082P07LogH3 := by
  have hBridge1 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt2 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge6 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge8 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P07LogH3 = N3.frac (12374951579180625904747076767838654530925103535781) (84441449611482536693513693107556495328440790817767) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P07LogH4 = N3.frac (396135252485113221734300) (3473192224771296898369041) := rfl
  have hInt19 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12063064230211790956216241872508070761205827259681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112475058171327007737361 : Int) * (396135252485113221734300 : Int) * (12063064230211790956216241872508070761205827259681 : Int) = (44555335566976421218690699332940538531325182300 : Int) * 3473192224771296898369041 * 3473192224771296898369041 := rfl
  have hBridge23 : ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH4) = N3.frac (44555335566976421218690699332940538531325182300) (12063064230211790956216241872508070761205827259681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12063064230211790956216241872508070761205827259681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84441449611482536693513693107556495328440790817767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12063064230211790956216241872508070761205827259681 + (44555335566976421218690699332940538531325182300 : Int) * 7) * (84441449611482536693513693107556495328440790817767 : Int) = (12374951579180625904747076767838654530925103535781 : Int) * 7 * 12063064230211790956216241872508070761205827259681 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH4)) = N3.frac (12374951579180625904747076767838654530925103535781) (84441449611482536693513693107556495328440790817767) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84441449611482536693513693107556495328440790817767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84441449611482536693513693107556495328440790817767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12374951579180625904747076767838654530925103535781 : Int) * 84441449611482536693513693107556495328440790817767 = (12374951579180625904747076767838654530925103535781 : Int) * 84441449611482536693513693107556495328440790817767 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH4)) = q11EdgeS004G035082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P07LogY ^ 2) 3 2 q11EdgeS004G035082P07LogH4 q11EdgeS004G035082P07LogH3 q11EdgeS004G035082P07LogH4_exact hBridge32
theorem q11EdgeS004G035082P07LogH2_exact : hsum (q11EdgeS004G035082P07LogY ^ 2) 2 4 = q11EdgeS004G035082P07LogH2 := by
  have hBridge1 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt2 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge6 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge8 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P07LogH2 = N3.frac (300240753232696875315170956651718502530681190868080765789851395299515621152) (1466406931195091978674142864388185151268630863686812875853608441354727757235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P07LogH3 = N3.frac (12374951579180625904747076767838654530925103535781) (84441449611482536693513693107556495328440790817767) := rfl
  have hInt19 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84441449611482536693513693107556495328440790817767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293281386239018395734828572877637030253726172737362575170721688270945551447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112475058171327007737361 : Int) * (12374951579180625904747076767838654530925103535781 : Int) * (293281386239018395734828572877637030253726172737362575170721688270945551447 : Int) = (1391873398735695916068476754816294455391003626143638123825941405714013941 : Int) * 3473192224771296898369041 * 84441449611482536693513693107556495328440790817767 := rfl
  have hBridge23 : ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH3) = N3.frac (1391873398735695916068476754816294455391003626143638123825941405714013941) (293281386239018395734828572877637030253726172737362575170721688270945551447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (293281386239018395734828572877637030253726172737362575170721688270945551447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1466406931195091978674142864388185151268630863686812875853608441354727757235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 293281386239018395734828572877637030253726172737362575170721688270945551447 + (1391873398735695916068476754816294455391003626143638123825941405714013941 : Int) * 5) * (1466406931195091978674142864388185151268630863686812875853608441354727757235 : Int) = (300240753232696875315170956651718502530681190868080765789851395299515621152 : Int) * 5 * 293281386239018395734828572877637030253726172737362575170721688270945551447 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH3)) = N3.frac (300240753232696875315170956651718502530681190868080765789851395299515621152) (1466406931195091978674142864388185151268630863686812875853608441354727757235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1466406931195091978674142864388185151268630863686812875853608441354727757235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1466406931195091978674142864388185151268630863686812875853608441354727757235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (300240753232696875315170956651718502530681190868080765789851395299515621152 : Int) * 1466406931195091978674142864388185151268630863686812875853608441354727757235 = (300240753232696875315170956651718502530681190868080765789851395299515621152 : Int) * 1466406931195091978674142864388185151268630863686812875853608441354727757235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH3)) = q11EdgeS004G035082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P07LogY ^ 2) 2 3 q11EdgeS004G035082P07LogH3 q11EdgeS004G035082P07LogH2 q11EdgeS004G035082P07LogH3_exact hBridge32
theorem q11EdgeS004G035082P07LogH1_exact : hsum (q11EdgeS004G035082P07LogY ^ 2) 1 5 = q11EdgeS004G035082P07LogH1 := by
  have hBridge1 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt2 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge6 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge8 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P07LogH1 = N3.frac (1731473980111094486757476968102848436038146518842927274673333113871813704104977618172445071088180417) (5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P07LogH2 = N3.frac (300240753232696875315170956651718502530681190868080765789851395299515621152) (1466406931195091978674142864388185151268630863686812875853608441354727757235) := rfl
  have hInt19 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1466406931195091978674142864388185151268630863686812875853608441354727757235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112475058171327007737361 : Int) * (300240753232696875315170956651718502530681190868080765789851395299515621152 : Int) * (5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635 : Int) = (33769596185250618399661973859732546747546957935167795328047574514416078935987721427164189992259872 : Int) * 3473192224771296898369041 * 1466406931195091978674142864388185151268630863686812875853608441354727757235 := rfl
  have hBridge23 : ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH2) = N3.frac (33769596185250618399661973859732546747546957935167795328047574514416078935987721427164189992259872) (5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635 + (33769596185250618399661973859732546747546957935167795328047574514416078935987721427164189992259872 : Int) * 3) * (5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635 : Int) = (1731473980111094486757476968102848436038146518842927274673333113871813704104977618172445071088180417 : Int) * 3 * 5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH2)) = N3.frac (1731473980111094486757476968102848436038146518842927274673333113871813704104977618172445071088180417) (5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1731473980111094486757476968102848436038146518842927274673333113871813704104977618172445071088180417 : Int) * 5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635 = (1731473980111094486757476968102848436038146518842927274673333113871813704104977618172445071088180417 : Int) * 5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH2)) = q11EdgeS004G035082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P07LogY ^ 2) 1 4 q11EdgeS004G035082P07LogH2 q11EdgeS004G035082P07LogH1 q11EdgeS004G035082P07LogH2_exact hBridge32
theorem q11EdgeS004G035082P07LogH0_exact : hsum (q11EdgeS004G035082P07LogY ^ 2) 0 6 = q11EdgeS004G035082P07LogH0 := by
  have hBridge1 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt2 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge6 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge8 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P07LogH0 = N3.frac (17884108635269291380492969131922714268540659738710094937792047009790542600410504650513194892352034866617054555343740791001572) (17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P07LogH1 = N3.frac (1731473980111094486757476968102848436038146518842927274673333113871813704104977618172445071088180417) (5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635) := rfl
  have hInt19 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112475058171327007737361 : Int) * (1731473980111094486757476968102848436038146518842927274673333113871813704104977618172445071088180417 : Int) * (17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035 : Int) = (194747636635134454829060185280088433475075285317687344655016661405041614228453797456171467168481440931231639983273719459537 : Int) * 3473192224771296898369041 * 5093113151777531605073444982729347667871798682723278438035856618072192875506969690235842643287761635 := rfl
  have hBridge23 : ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH1) = N3.frac (194747636635134454829060185280088433475075285317687344655016661405041614228453797456171467168481440931231639983273719459537) (17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035 + (194747636635134454829060185280088433475075285317687344655016661405041614228453797456171467168481440931231639983273719459537 : Int) * 1) * (17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035 : Int) = (17884108635269291380492969131922714268540659738710094937792047009790542600410504650513194892352034866617054555343740791001572 : Int) * 1 * 17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH1)) = N3.frac (17884108635269291380492969131922714268540659738710094937792047009790542600410504650513194892352034866617054555343740791001572) (17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17884108635269291380492969131922714268540659738710094937792047009790542600410504650513194892352034866617054555343740791001572 : Int) * 17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035 = (17884108635269291380492969131922714268540659738710094937792047009790542600410504650513194892352034866617054555343740791001572 : Int) * 17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P07LogY ^ 2) * q11EdgeS004G035082P07LogH1)) = q11EdgeS004G035082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P07LogY ^ 2) 0 5 q11EdgeS004G035082P07LogH1 q11EdgeS004G035082P07LogH0 q11EdgeS004G035082P07LogH1_exact hBridge32
theorem q11EdgeS004G035082P07LogP0_exact : (q11EdgeS004G035082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P07LogP0 := by
  have hBridge1 : q11EdgeS004G035082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082P07LogP1_exact : (q11EdgeS004G035082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P07LogP1 := by
  have hBridge1 : q11EdgeS004G035082P07LogP1 = N3.frac (112475058171327007737361) (3473192224771296898369041) := rfl
  have hBridge2 : q11EdgeS004G035082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt4 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge8 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge10 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (112475058171327007737361 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1 * 3473192224771296898369041 := rfl
  have hBridge15 : (q11EdgeS004G035082P07LogP0 * (q11EdgeS004G035082P07LogY ^ 2)) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112475058171327007737361 : Int) * 3473192224771296898369041 = (112475058171327007737361 : Int) * 3473192224771296898369041 := rfl
  have hBridge19 : (q11EdgeS004G035082P07LogP0 * (q11EdgeS004G035082P07LogY ^ 2)) = q11EdgeS004G035082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P07LogY ^ 2) 0 q11EdgeS004G035082P07LogP0 q11EdgeS004G035082P07LogP1 q11EdgeS004G035082P07LogP0_exact hBridge19
theorem q11EdgeS004G035082P07LogP2_exact : (q11EdgeS004G035082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P07LogP2 := by
  have hBridge1 : q11EdgeS004G035082P07LogP2 = N3.frac (12650638710643394293805198064113755960755244321) (12063064230211790956216241872508070761205827259681) := rfl
  have hBridge2 : q11EdgeS004G035082P07LogP1 = N3.frac (112475058171327007737361) (3473192224771296898369041) := rfl
  have hBridge3 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt4 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge8 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge10 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge9.trans hBridge8
  have hInt11 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12063064230211790956216241872508070761205827259681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112475058171327007737361 : Int) * (112475058171327007737361 : Int) * (12063064230211790956216241872508070761205827259681 : Int) = (12650638710643394293805198064113755960755244321 : Int) * 3473192224771296898369041 * 3473192224771296898369041 := rfl
  have hBridge15 : (q11EdgeS004G035082P07LogP1 * (q11EdgeS004G035082P07LogY ^ 2)) = N3.frac (12650638710643394293805198064113755960755244321) (12063064230211790956216241872508070761205827259681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12063064230211790956216241872508070761205827259681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12063064230211790956216241872508070761205827259681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12650638710643394293805198064113755960755244321 : Int) * 12063064230211790956216241872508070761205827259681 = (12650638710643394293805198064113755960755244321 : Int) * 12063064230211790956216241872508070761205827259681 := rfl
  have hBridge19 : (q11EdgeS004G035082P07LogP1 * (q11EdgeS004G035082P07LogY ^ 2)) = q11EdgeS004G035082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P07LogY ^ 2) 1 q11EdgeS004G035082P07LogP1 q11EdgeS004G035082P07LogP2 q11EdgeS004G035082P07LogP1_exact hBridge19
theorem q11EdgeS004G035082P07LogP3_exact : (q11EdgeS004G035082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P07LogP3 := by
  have hBridge1 : q11EdgeS004G035082P07LogP3 = N3.frac (1422881324884057066773568091959929505525090394846234296049124954776881) (41897340891288342247832653268233861464818024676766082167245955467277935921) := rfl
  have hBridge2 : q11EdgeS004G035082P07LogP2 = N3.frac (12650638710643394293805198064113755960755244321) (12063064230211790956216241872508070761205827259681) := rfl
  have hBridge3 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt4 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge8 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge10 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge9.trans hBridge8
  have hInt11 : (12063064230211790956216241872508070761205827259681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41897340891288342247832653268233861464818024676766082167245955467277935921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12650638710643394293805198064113755960755244321 : Int) * (112475058171327007737361 : Int) * (41897340891288342247832653268233861464818024676766082167245955467277935921 : Int) = (1422881324884057066773568091959929505525090394846234296049124954776881 : Int) * 12063064230211790956216241872508070761205827259681 * 3473192224771296898369041 := rfl
  have hBridge15 : (q11EdgeS004G035082P07LogP2 * (q11EdgeS004G035082P07LogY ^ 2)) = N3.frac (1422881324884057066773568091959929505525090394846234296049124954776881) (41897340891288342247832653268233861464818024676766082167245955467277935921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41897340891288342247832653268233861464818024676766082167245955467277935921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41897340891288342247832653268233861464818024676766082167245955467277935921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1422881324884057066773568091959929505525090394846234296049124954776881 : Int) * 41897340891288342247832653268233861464818024676766082167245955467277935921 = (1422881324884057066773568091959929505525090394846234296049124954776881 : Int) * 41897340891288342247832653268233861464818024676766082167245955467277935921 := rfl
  have hBridge19 : (q11EdgeS004G035082P07LogP2 * (q11EdgeS004G035082P07LogY ^ 2)) = q11EdgeS004G035082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P07LogY ^ 2) 2 q11EdgeS004G035082P07LogP2 q11EdgeS004G035082P07LogP3 q11EdgeS004G035082P07LogP2_exact hBridge19
theorem q11EdgeS004G035082P07LogP4_exact : (q11EdgeS004G035082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P07LogP4 := by
  have hBridge1 : q11EdgeS004G035082P07LogP4 = N3.frac (160038659787229161618424259875490175529266290583842384406654225934839737774110200304402751041) (145517518622215188716384142363695647653479962363522241086738760516348367871627705435309789808221761) := rfl
  have hBridge2 : q11EdgeS004G035082P07LogP3 = N3.frac (1422881324884057066773568091959929505525090394846234296049124954776881) (41897340891288342247832653268233861464818024676766082167245955467277935921) := rfl
  have hBridge3 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt4 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge8 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge10 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge9.trans hBridge8
  have hInt11 : (41897340891288342247832653268233861464818024676766082167245955467277935921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145517518622215188716384142363695647653479962363522241086738760516348367871627705435309789808221761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1422881324884057066773568091959929505525090394846234296049124954776881 : Int) * (112475058171327007737361 : Int) * (145517518622215188716384142363695647653479962363522241086738760516348367871627705435309789808221761 : Int) = (160038659787229161618424259875490175529266290583842384406654225934839737774110200304402751041 : Int) * 41897340891288342247832653268233861464818024676766082167245955467277935921 * 3473192224771296898369041 := rfl
  have hBridge15 : (q11EdgeS004G035082P07LogP3 * (q11EdgeS004G035082P07LogY ^ 2)) = N3.frac (160038659787229161618424259875490175529266290583842384406654225934839737774110200304402751041) (145517518622215188716384142363695647653479962363522241086738760516348367871627705435309789808221761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145517518622215188716384142363695647653479962363522241086738760516348367871627705435309789808221761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145517518622215188716384142363695647653479962363522241086738760516348367871627705435309789808221761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160038659787229161618424259875490175529266290583842384406654225934839737774110200304402751041 : Int) * 145517518622215188716384142363695647653479962363522241086738760516348367871627705435309789808221761 = (160038659787229161618424259875490175529266290583842384406654225934839737774110200304402751041 : Int) * 145517518622215188716384142363695647653479962363522241086738760516348367871627705435309789808221761 := rfl
  have hBridge19 : (q11EdgeS004G035082P07LogP3 * (q11EdgeS004G035082P07LogY ^ 2)) = q11EdgeS004G035082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P07LogY ^ 2) 3 q11EdgeS004G035082P07LogP3 q11EdgeS004G035082P07LogP4 q11EdgeS004G035082P07LogP3_exact hBridge19
theorem q11EdgeS004G035082P07LogP5_exact : (q11EdgeS004G035082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P07LogP5 := by
  have hBridge1 : q11EdgeS004G035082P07LogP5 = N3.frac (18000357569229812315967137800677816611865261848247671839154049219294347548640671664671823669875519043075381197342801) (505410314246690197876111684189789309573302412954068788375343724239585742462344310087343526433815812162452083296013344901201) := rfl
  have hBridge2 : q11EdgeS004G035082P07LogP4 = N3.frac (160038659787229161618424259875490175529266290583842384406654225934839737774110200304402751041) (145517518622215188716384142363695647653479962363522241086738760516348367871627705435309789808221761) := rfl
  have hBridge3 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt4 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge8 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge10 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge9.trans hBridge8
  have hInt11 : (145517518622215188716384142363695647653479962363522241086738760516348367871627705435309789808221761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (505410314246690197876111684189789309573302412954068788375343724239585742462344310087343526433815812162452083296013344901201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (160038659787229161618424259875490175529266290583842384406654225934839737774110200304402751041 : Int) * (112475058171327007737361 : Int) * (505410314246690197876111684189789309573302412954068788375343724239585742462344310087343526433815812162452083296013344901201 : Int) = (18000357569229812315967137800677816611865261848247671839154049219294347548640671664671823669875519043075381197342801 : Int) * 145517518622215188716384142363695647653479962363522241086738760516348367871627705435309789808221761 * 3473192224771296898369041 := rfl
  have hBridge15 : (q11EdgeS004G035082P07LogP4 * (q11EdgeS004G035082P07LogY ^ 2)) = N3.frac (18000357569229812315967137800677816611865261848247671839154049219294347548640671664671823669875519043075381197342801) (505410314246690197876111684189789309573302412954068788375343724239585742462344310087343526433815812162452083296013344901201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (505410314246690197876111684189789309573302412954068788375343724239585742462344310087343526433815812162452083296013344901201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (505410314246690197876111684189789309573302412954068788375343724239585742462344310087343526433815812162452083296013344901201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18000357569229812315967137800677816611865261848247671839154049219294347548640671664671823669875519043075381197342801 : Int) * 505410314246690197876111684189789309573302412954068788375343724239585742462344310087343526433815812162452083296013344901201 = (18000357569229812315967137800677816611865261848247671839154049219294347548640671664671823669875519043075381197342801 : Int) * 505410314246690197876111684189789309573302412954068788375343724239585742462344310087343526433815812162452083296013344901201 := rfl
  have hBridge19 : (q11EdgeS004G035082P07LogP4 * (q11EdgeS004G035082P07LogY ^ 2)) = q11EdgeS004G035082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P07LogY ^ 2) 4 q11EdgeS004G035082P07LogP4 q11EdgeS004G035082P07LogP5 q11EdgeS004G035082P07LogP4_exact hBridge19
theorem q11EdgeS004G035082P07LogP6_exact : (q11EdgeS004G035082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P07LogP6 := by
  have hBridge1 : q11EdgeS004G035082P07LogP6 = N3.frac (2024591264703809556106218847096481531593446401818195622946961509481186679268373470557412515826187343075617311807932721403382603380492088161) (1755387173760822220782526901052283897839860968465042476267974785087633087622065985909340306989031706988599681039225624767177549421568508590182118241) := rfl
  have hBridge2 : q11EdgeS004G035082P07LogP5 = N3.frac (18000357569229812315967137800677816611865261848247671839154049219294347548640671664671823669875519043075381197342801) (505410314246690197876111684189789309573302412954068788375343724239585742462344310087343526433815812162452083296013344901201) := rfl
  have hBridge3 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hInt4 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge8 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge10 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge9.trans hBridge8
  have hInt11 : (505410314246690197876111684189789309573302412954068788375343724239585742462344310087343526433815812162452083296013344901201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1755387173760822220782526901052283897839860968465042476267974785087633087622065985909340306989031706988599681039225624767177549421568508590182118241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18000357569229812315967137800677816611865261848247671839154049219294347548640671664671823669875519043075381197342801 : Int) * (112475058171327007737361 : Int) * (1755387173760822220782526901052283897839860968465042476267974785087633087622065985909340306989031706988599681039225624767177549421568508590182118241 : Int) = (2024591264703809556106218847096481531593446401818195622946961509481186679268373470557412515826187343075617311807932721403382603380492088161 : Int) * 505410314246690197876111684189789309573302412954068788375343724239585742462344310087343526433815812162452083296013344901201 * 3473192224771296898369041 := rfl
  have hBridge15 : (q11EdgeS004G035082P07LogP5 * (q11EdgeS004G035082P07LogY ^ 2)) = N3.frac (2024591264703809556106218847096481531593446401818195622946961509481186679268373470557412515826187343075617311807932721403382603380492088161) (1755387173760822220782526901052283897839860968465042476267974785087633087622065985909340306989031706988599681039225624767177549421568508590182118241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1755387173760822220782526901052283897839860968465042476267974785087633087622065985909340306989031706988599681039225624767177549421568508590182118241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1755387173760822220782526901052283897839860968465042476267974785087633087622065985909340306989031706988599681039225624767177549421568508590182118241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2024591264703809556106218847096481531593446401818195622946961509481186679268373470557412515826187343075617311807932721403382603380492088161 : Int) * 1755387173760822220782526901052283897839860968465042476267974785087633087622065985909340306989031706988599681039225624767177549421568508590182118241 = (2024591264703809556106218847096481531593446401818195622946961509481186679268373470557412515826187343075617311807932721403382603380492088161 : Int) * 1755387173760822220782526901052283897839860968465042476267974785087633087622065985909340306989031706988599681039225624767177549421568508590182118241 := rfl
  have hBridge19 : (q11EdgeS004G035082P07LogP5 * (q11EdgeS004G035082P07LogY ^ 2)) = q11EdgeS004G035082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P07LogY ^ 2) 5 q11EdgeS004G035082P07LogP5 q11EdgeS004G035082P07LogP6 q11EdgeS004G035082P07LogP5_exact hBridge19
def q11EdgeS004G035082P07LogPositive : QI := ⟨((362041690955 : Rat) / 1099511627776), ((362041691901 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G035082P07LogPositive_exact : logPos q11EdgeS004G035082P07LogArgument q11EdgeS004G035082P07LogK = q11EdgeS004G035082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082P07LogArgument q11EdgeS004G035082P07LogK q11EdgeS004G035082P07LogDown q11EdgeS004G035082P07LogUp q11EdgeS004G035082P07LogY q11EdgeS004G035082P07LogH0 q11EdgeS004G035082P07LogP6 q11EdgeS004G035082P07LogPositive
    q11EdgeS004G035082P07LogDown_exact q11EdgeS004G035082P07LogUp_exact q11EdgeS004G035082P07LogY_exact q11EdgeS004G035082P07LogH0_exact q11EdgeS004G035082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P07LogDown = N3.frac (764138614295) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082P07LogUp = N3.frac (95517326787) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G035082P07LogY = N3.frac (-335373013481) (1863650242071) := rfl
  have hBridge7 : q11EdgeS004G035082P07LogH0 = N3.frac (17884108635269291380492969131922714268540659738710094937792047009790542600410504650513194892352034866617054555343740791001572) (17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035) := rfl
  have hBridge8 : q11EdgeS004G035082P07LogP6 = N3.frac (2024591264703809556106218847096481531593446401818195622946961509481186679268373470557412515826187343075617311807932721403382603380492088161) (1755387173760822220782526901052283897839860968465042476267974785087633087622065985909340306989031706988599681039225624767177549421568508590182118241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (764138614295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 764138614294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1863650242071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1863650242070 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-335373013481 : Int) * 1 < (0 : Int) * 1863650242071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335373013480 rfl
  have hBridge16 : q11EdgeS004G035082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G035082P07LogY) = N3.frac (335373013481) (1863650242071) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-335373013481) (1863650242071))
  have hInt18 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-335373013481 : Int) * (17884108635269291380492969131922714268540659738710094937792047009790542600410504650513194892352034866617054555343740791001572 : Int) * (32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485 : Int) = (-5997847406431836570215385637106033319833397732747054607122922038189069382513776972290574904201159333119743474253808840889539809848192132 : Int) * 1863650242071 * 17689360998634156925663908946642625835065584453392407593137030348385500986182050853057023425183553425685822915360467071542035 := rfl
  have hBridge22 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogH0) = N3.frac (-5997847406431836570215385637106033319833397732747054607122922038189069382513776972290574904201159333119743474253808840889539809848192132) (32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5997847406431836570215385637106033319833397732747054607122922038189069382513776972290574904201159333119743474253808840889539809848192132 : Int) * (32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485 : Int) = (-11995694812863673140430771274212066639666795465494109214245844076378138765027553944581149808402318666239486948507617681779079619696384264 : Int) * 1 * 32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogH0)) = N3.frac (-11995694812863673140430771274212066639666795465494109214245844076378138765027553944581149808402318666239486948507617681779079619696384264) (32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1755387173760822220782526901052283897839860968465042476267974785087633087622065985909340306989031706988599681039225624767177549421568508590182118241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3271427731307684871217352066193158350836672327872860908198108480893491604695292428401077338180026393871198138006066224443736652994942717062603347593815194717111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335373013481 : Int) * (2024591264703809556106218847096481531593446401818195622946961509481186679268373470557412515826187343075617311807932721403382603380492088161 : Int) * (3271427731307684871217352066193158350836672327872860908198108480893491604695292428401077338180026393871198138006066224443736652994942717062603347593815194717111 : Int) = (678993273511025561732067559275224578402756427528224663565686515267222129502149839158193864254654053662130576715358801057957651082526649255232893498441 : Int) * 1863650242071 * 1755387173760822220782526901052283897839860968465042476267974785087633087622065985909340306989031706988599681039225624767177549421568508590182118241 := rfl
  have hBridge32 : ((-q11EdgeS004G035082P07LogY) * q11EdgeS004G035082P07LogP6) = N3.frac (678993273511025561732067559275224578402756427528224663565686515267222129502149839158193864254654053662130576715358801057957651082526649255232893498441) (3271427731307684871217352066193158350836672327872860908198108480893491604695292428401077338180026393871198138006066224443736652994942717062603347593815194717111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1863650242071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-335373013481 : Int) * (-335373013481 : Int) * (3473192224771296898369041 : Int) = (112475058171327007737361 : Int) * 1863650242071 * 1863650242071 := rfl
  have hBridge37 : (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) = N3.frac (112475058171327007737361) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G035082P07LogY ^ 2) = (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogY) := pow_two q11EdgeS004G035082P07LogY
  have hBridge39 : (q11EdgeS004G035082P07LogY ^ 2) = N3.frac (112475058171327007737361) (3473192224771296898369041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3473192224771296898369041 - (112475058171327007737361 : Int) * 1) * (3473192224771296898369041 : Int) = (3360717166599969890631680 : Int) * 1 * 3473192224771296898369041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G035082P07LogY ^ 2)) = N3.frac (3360717166599969890631680) (3473192224771296898369041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3271427731307684871217352066193158350836672327872860908198108480893491604695292428401077338180026393871198138006066224443736652994942717062603347593815194717111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3473192224771296898369041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3165486568086765456488189121189305804592950339090618250401431794202771953511981808180942323501051450169200863911851409360150113371922515493385019711049464545280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3360717166599969890631680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (678993273511025561732067559275224578402756427528224663565686515267222129502149839158193864254654053662130576715358801057957651082526649255232893498441 : Int) * 3473192224771296898369041 * (3165486568086765456488189121189305804592950339090618250401431794202771953511981808180942323501051450169200863911851409360150113371922515493385019711049464545280 : Int) = (678993273511025561732067559275224578402756427528224663565686515267222129502149839158193864254654053662130576715358801057957651082526649255232893498441 : Int) * 3271427731307684871217352066193158350836672327872860908198108480893491604695292428401077338180026393871198138006066224443736652994942717062603347593815194717111 * (3360717166599969890631680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G035082P07LogY) * q11EdgeS004G035082P07LogP6) / ((1 : Rat) - (q11EdgeS004G035082P07LogY ^ 2))) = N3.frac (678993273511025561732067559275224578402756427528224663565686515267222129502149839158193864254654053662130576715358801057957651082526649255232893498441) (3165486568086765456488189121189305804592950339090618250401431794202771953511981808180942323501051450169200863911851409360150113371922515493385019711049464545280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3165486568086765456488189121189305804592950339090618250401431794202771953511981808180942323501051450169200863911851409360150113371922515493385019711049464545280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (678993273511025561732067559275224578402756427528224663565686515267222129502149839158193864254654053662130576715358801057957651082526649255232893498441 : Int) * (1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640 : Int) = (678993273511025561732067559275224578402756427528224663565686515267222129502149839158193864254654053662130576715358801057957651082526649255232893498441 : Int) * 1 * 3165486568086765456488189121189305804592950339090618250401431794202771953511981808180942323501051450169200863911851409360150113371922515493385019711049464545280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G035082P07LogY) * q11EdgeS004G035082P07LogP6) / ((1 : Rat) - (q11EdgeS004G035082P07LogY ^ 2)))) = N3.frac (678993273511025561732067559275224578402756427528224663565686515267222129502149839158193864254654053662130576715358801057957651082526649255232893498441) (1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G035082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G035082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G035082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G035082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((95517326787 : Int) * 1099511627776 - (764138614295 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G035082P07LogUp - q11EdgeS004G035082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (764138614295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (764138614295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (764138614295 : Int) = (1 : Int) * 1099511627776 * (764138614295 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G035082P07LogUp - q11EdgeS004G035082P07LogDown) / q11EdgeS004G035082P07LogDown) = N3.frac (1) (764138614295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11995694812863673140430771274212066639666795465494109214245844076378138765027553944581149808402318666239486948507617681779079619696384264 : Int) * 1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640 - (678993273511025561732067559275224578402756427528224663565686515267222129502149839158193864254654053662130576715358801057957651082526649255232893498441 : Int) * 32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485) * (1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640 : Int) = (-575916250434495554165077714793697772469733422660825694317146103454340950505432119558860452348298252799896187544741107831970064742625246012723311232941793096777 : Int) * 32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485 * 1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P07LogY) * q11EdgeS004G035082P07LogP6) / ((1 : Rat) - (q11EdgeS004G035082P07LogY ^ 2))))) = N3.frac (-575916250434495554165077714793697772469733422660825694317146103454340950505432119558860452348298252799896187544741107831970064742625246012723311232941793096777) (1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G035082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (150942161945665619682702499446358957509658352808504974861213292799128148723219957741782299208691189297161143489449091403968339603992582106274844155838464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-575916250434495554165077714793697772469733422660825694317146103454340950505432119558860452348298252799896187544741107831970064742625246012723311232941793096777 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640) * (150942161945665619682702499446358957509658352808504974861213292799128148723219957741782299208691189297161143489449091403968339603992582106274844155838464000000000000000000000 : Int) = (49701480336223970364510864463216606490236610407032400772428770820053421841323359288337535380342384594694466189117960551253265018590673255391516434629784406439449819040249863 : Int) * 1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P07LogY) * q11EdgeS004G035082P07LogP6) / ((1 : Rat) - (q11EdgeS004G035082P07LogY ^ 2))))) + ((q11EdgeS004G035082P07LogK : Rat) * L2.lo)) = N3.frac (49701480336223970364510864463216606490236610407032400772428770820053421841323359288337535380342384594694466189117960551253265018590673255391516434629784406439449819040249863) (150942161945665619682702499446358957509658352808504974861213292799128148723219957741782299208691189297161143489449091403968339603992582106274844155838464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (105516218936225515216272970706310193486431677969687275013381059806759065117066060272698077450035048338973362130395046978671670445730750516446167323701648818176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11995694812863673140430771274212066639666795465494109214245844076378138765027553944581149808402318666239486948507617681779079619696384264 : Int) * 1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640 + (678993273511025561732067559275224578402756427528224663565686515267222129502149839158193864254654053662130576715358801057957651082526649255232893498441 : Int) * 32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485) * (105516218936225515216272970706310193486431677969687275013381059806759065117066060272698077450035048338973362130395046978671670445730750516446167323701648818176 : Int) = (-38394416605100600476201772755304176927952284390354189284046451754864527998065857370304051602127368286039205348031996960083497508447329589844667514831733739993 : Int) * 32966781907185852854882545060798632260247054986725854628103325087042712376924788298374953756710046899387345185404373402102938003001954485 * 1582743284043382728244094560594652902296475169545309125200715897101385976755990904090471161750525725084600431955925704680075056685961257746692509855524732272640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P07LogY) * q11EdgeS004G035082P07LogP6) / ((1 : Rat) - (q11EdgeS004G035082P07LogY ^ 2))))) = N3.frac (-38394416605100600476201772755304176927952284390354189284046451754864527998065857370304051602127368286039205348031996960083497508447329589844667514831733739993) (105516218936225515216272970706310193486431677969687275013381059806759065117066060272698077450035048338973362130395046978671670445730750516446167323701648818176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (105516218936225515216272970706310193486431677969687275013381059806759065117066060272698077450035048338973362130395046978671670445730750516446167323701648818176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (764138614295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (527581094681127576081364853531550967432158389848436375066905299033795325585330301363490387250175241694866810651975234893358352228653752582230836618508244090880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38394416605100600476201772755304176927952284390354189284046451754864527998065857370304051602127368286039205348031996960083497508447329589844667514831733739993 : Int) * 764138614295 + (1 : Int) * 105516218936225515216272970706310193486431677969687275013381059806759065117066060272698077450035048338973362130395046978671670445730750516446167323701648818176) * (527581094681127576081364853531550967432158389848436375066905299033795325585330301363490387250175241694866810651975234893358352228653752582230836618508244090880 : Int) = (-191972083024812576475536362770352680376350214846189638506244351679183389893529812002537576943149785381041188836373343246094836892405495180743476817009872247101 : Int) * 105516218936225515216272970706310193486431677969687275013381059806759065117066060272698077450035048338973362130395046978671670445730750516446167323701648818176 * 764138614295 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P07LogY) * q11EdgeS004G035082P07LogP6) / ((1 : Rat) - (q11EdgeS004G035082P07LogY ^ 2))))) + ((q11EdgeS004G035082P07LogUp - q11EdgeS004G035082P07LogDown) / q11EdgeS004G035082P07LogDown)) = N3.frac (-191972083024812576475536362770352680376350214846189638506244351679183389893529812002537576943149785381041188836373343246094836892405495180743476817009872247101) (527581094681127576081364853531550967432158389848436375066905299033795325585330301363490387250175241694866810651975234893358352228653752582230836618508244090880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G035082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (527581094681127576081364853531550967432158389848436375066905299033795325585330301363490387250175241694866810651975234893358352228653752582230836618508244090880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (50314053981888539894234166482119652503219450936168324953737764266376049574406652580594099736230396432387047829816363801322779867997527368758281385279488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-191972083024812576475536362770352680376350214846189638506244351679183389893529812002537576943149785381041188836373343246094836892405495180743476817009872247101 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 527581094681127576081364853531550967432158389848436375066905299033795325585330301363490387250175241694866810651975234893358352228653752582230836618508244090880) * (50314053981888539894234166482119652503219450936168324953737764266376049574406652580594099736230396432387047829816363801322779867997527368758281385279488000000000000000000000 : Int) = (16567160155309730664234950126663884408950497710688765793616365798327746663313491418826653241646571167263238842791784599580115976292356623637743098201171422032903602738539859 : Int) * 527581094681127576081364853531550967432158389848436375066905299033795325585330301363490387250175241694866810651975234893358352228653752582230836618508244090880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P07LogY) * q11EdgeS004G035082P07LogP6) / ((1 : Rat) - (q11EdgeS004G035082P07LogY ^ 2))))) + ((q11EdgeS004G035082P07LogUp - q11EdgeS004G035082P07LogDown) / q11EdgeS004G035082P07LogDown)) + ((q11EdgeS004G035082P07LogK : Rat) * L2.hi)) = N3.frac (16567160155309730664234950126663884408950497710688765793616365798327746663313491418826653241646571167263238842791784599580115976292356623637743098201171422032903602738539859) (50314053981888539894234166482119652503219450936168324953737764266376049574406652580594099736230396432387047829816363801322779867997527368758281385279488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (150942161945665619682702499446358957509658352808504974861213292799128148723219957741782299208691189297161143489449091403968339603992582106274844155838464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (362041690955 : Int) * 150942161945665619682702499446358957509658352808504974861213292799128148723219957741782299208691189297161143489449091403968339603992582106274844155838464000000000000000000000 ≤ (49701480336223970364510864463216606490236610407032400772428770820053421841323359288337535380342384594694466189117960551253265018590673255391516434629784406439449819040249863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146239649859381184223455184247195964893822486582930577451908118538960179853985597957929952363720162934946010104779029912180557454855109061993106266288326914813764928890994688 rfl
  have hInt115 : (49701480336223970364510864463216606490236610407032400772428770820053421841323359288337535380342384594694466189117960551253265018590673255391516434629784406439449819040249863 : Int) * 1099511627776 < ((362041690955 : Int)+1) * 150942161945665619682702499446358957509658352808504974861213292799128148723219957741782299208691189297161143489449091403968339603992582106274844155838464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4702512086284435459247315199162992615835866225574397409305174260167968869234359783852346844971026362215133384670061491787782149137473044281737889550137085186235071109005311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P07LogY) * q11EdgeS004G035082P07LogP6) / ((1 : Rat) - (q11EdgeS004G035082P07LogY ^ 2))))) + ((q11EdgeS004G035082P07LogK : Rat) * L2.lo))) = N3.frac (362041690955) 1099511627776 := root129_rdn_cert (362041690955 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (50314053981888539894234166482119652503219450936168324953737764266376049574406652580594099736230396432387047829816363801322779867997527368758281385279488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((362041691901 : Int)-1) * 50314053981888539894234166482119652503219450936168324953737764266376049574406652580594099736230396432387047829816363801322779867997527368758281385279488000000000000000000000 < (16567160155309730664234950126663884408950497710688765793616365798327746663313491418826653241646571167263238842791784599580115976292356623637743098201171422032903602738539859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39431991555927031505514836410629187765347122415349424670647202969510132802112302034932086017501351170926032387487001794988982921226917591217817863663311278746811698547523583 rfl
  have hInt119 : (16567160155309730664234950126663884408950497710688765793616365798327746663313491418826653241646571167263238842791784599580115976292356623637743098201171422032903602738539859 : Int) * 1099511627776 ≤ (362041691901 : Int) * 50314053981888539894234166482119652503219450936168324953737764266376049574406652580594099736230396432387047829816363801322779867997527368758281385279488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10882062425961508388719330071490464737872328520818900283090561296865916772294350545662013718729045261461015442329362006333796946770609777540463521616176721253188301452476416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P07LogY) * q11EdgeS004G035082P07LogP6) / ((1 : Rat) - (q11EdgeS004G035082P07LogY ^ 2))))) + ((q11EdgeS004G035082P07LogUp - q11EdgeS004G035082P07LogDown) / q11EdgeS004G035082P07LogDown)) + ((q11EdgeS004G035082P07LogK : Rat) * L2.hi))) = N3.frac (362041691901) 1099511627776 := root129_rup_cert (362041691901 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G035082P07LogPositive.lo = N3.frac (362041690955) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G035082P07LogPositive.hi = N3.frac (362041691901) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (362041690955 : Int) * 1099511627776 = (362041690955 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P07LogY) * q11EdgeS004G035082P07LogP6) / ((1 : Rat) - (q11EdgeS004G035082P07LogY ^ 2))))) + ((q11EdgeS004G035082P07LogK : Rat) * L2.lo))) = q11EdgeS004G035082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (362041691901 : Int) * 1099511627776 = (362041691901 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G035082P07LogY * q11EdgeS004G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P07LogY) * q11EdgeS004G035082P07LogP6) / ((1 : Rat) - (q11EdgeS004G035082P07LogY ^ 2))))) + ((q11EdgeS004G035082P07LogUp - q11EdgeS004G035082P07LogDown) / q11EdgeS004G035082P07LogDown)) + ((q11EdgeS004G035082P07LogK : Rat) * L2.hi))) = q11EdgeS004G035082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G035082P07LogValue : QI := ⟨((362041690955 : Rat) / 1099511627776), ((362041691901 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G035082P07LogValue_exact : logI q11EdgeS004G035082P07LogArgument = q11EdgeS004G035082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082P07LogArgument q11EdgeS004G035082P07LogK q11EdgeS004G035082P07LogPositive q11EdgeS004G035082P07LogValue q11EdgeS004G035082P07LogK_exact q11EdgeS004G035082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P07LogArgument = N3.frac (24135610313777630041874999511401369) (17364247590029039325249501656640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17364247590029039325249501656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17364247590029039325249501656640624 rfl
  have hInt7 : (0 : Int) * 17364247590029039325249501656640625 < (24135610313777630041874999511401369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24135610313777630041874999511401368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P07LogPositive.lo = N3.frac (362041690955) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G035082P07LogPositive.hi = N3.frac (362041691901) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G035082P07LogValue.lo = N3.frac (362041690955) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G035082P07LogValue.hi = N3.frac (362041691901) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (362041690955 : Int) * 1099511627776 = (362041690955 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G035082P07LogPositive.lo = q11EdgeS004G035082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (362041691901 : Int) * 1099511627776 = (362041691901 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G035082P07LogPositive.hi = q11EdgeS004G035082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082P07AtanMagnitude : Rat := ((81630438866399963 : Rat) / 132182002421875000)
def q11EdgeS004G035082P07AtanReduced : Rat := ((81630438866399963 : Rat) / 132182002421875000)
def q11EdgeS004G035082P07AtanRatio : Rat := ((31078875310924926 : Rat) / 345994443710149963)
def q11EdgeS004G035082P07AtanDown : Rat := ((98763391735 : Rat) / 1099511627776)
def q11EdgeS004G035082P07AtanUp : Rat := ((12345423967 : Rat) / 137438953472)
def q11EdgeS004G035082P07AtanIndex : Nat := 2
theorem q11EdgeS004G035082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082P07AtanArgument = q11EdgeS004G035082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082P07AtanArgument = N3.frac (81630438866399963) (132182002421875000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132182002421875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132182002421874999 rfl
  have hInt5 : (0 : Int) * 132182002421875000 ≤ (81630438866399963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81630438866399963 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P07AtanMagnitude = N3.frac (81630438866399963) (132182002421875000) := rfl
  have hInt8 : (132182002421875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132182002421875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (81630438866399963 : Int) * 132182002421875000 = (81630438866399963 : Int) * 132182002421875000 := rfl
  have hBridge11 : q11EdgeS004G035082P07AtanArgument = q11EdgeS004G035082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082P07AtanMagnitude = q11EdgeS004G035082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G035082P07AtanMagnitude = N3.frac (81630438866399963) (132182002421875000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (132182002421875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132182002421874999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (81630438866399963 : Int) * 1 ≤ (1 : Int) * 132182002421875000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50551563555475037 rfl
  have hBridge6 : q11EdgeS004G035082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P07AtanReduced = N3.frac (81630438866399963) (132182002421875000) := rfl
  have hInt8 : (132182002421875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132182002421875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (81630438866399963 : Int) * 132182002421875000 = (81630438866399963 : Int) * 132182002421875000 := rfl
  have hBridge11 : q11EdgeS004G035082P07AtanMagnitude = q11EdgeS004G035082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P07AtanIndex_exact : atIdx q11EdgeS004G035082P07AtanReduced = q11EdgeS004G035082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G035082P07AtanReduced = N3.frac (81630438866399963) (132182002421875000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (132182002421875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132182002421874999 rfl
  have hInt12 : (1 : Int) * 132182002421875000 ≤ (81630438866399963 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 520861508509324704 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (132182002421875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132182002421874999 rfl
  have hInt24 : (3 : Int) * 132182002421875000 ≤ (81630438866399963 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 256497503665574704 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (132182002421875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132182002421874999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (81630438866399963 : Int) * 8 < (5 : Int) * 132182002421875000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7866501178175295 rfl
  have hBridge37 : q11EdgeS004G035082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G035082P07AtanIndex]
theorem q11EdgeS004G035082P07AtanRatio_exact : (q11EdgeS004G035082P07AtanReduced - (q11EdgeS004G035082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082P07AtanReduced * ((q11EdgeS004G035082P07AtanIndex : Rat) / 4)) = q11EdgeS004G035082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G035082P07AtanReduced = N3.frac (81630438866399963) (132182002421875000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G035082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G035082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G035082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (132182002421875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132182002421875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((81630438866399963 : Int) * 2 - (1 : Int) * 132182002421875000) * (132182002421875000 : Int) = (15539437655462463 : Int) * 132182002421875000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G035082P07AtanReduced - ((q11EdgeS004G035082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (15539437655462463) (132182002421875000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (132182002421875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (264364004843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81630438866399963 : Int) * (1 : Int) * (264364004843750000 : Int) = (81630438866399963 : Int) * 132182002421875000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G035082P07AtanReduced * ((q11EdgeS004G035082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (81630438866399963) (264364004843750000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (264364004843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (264364004843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 264364004843750000 + (81630438866399963 : Int) * 1) * (264364004843750000 : Int) = (345994443710149963 : Int) * 1 * 264364004843750000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082P07AtanReduced * ((q11EdgeS004G035082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (345994443710149963) (264364004843750000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (132182002421875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (264364004843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345994443710149963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345994443710149963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15539437655462463 : Int) * 264364004843750000 * (345994443710149963 : Int) = (31078875310924926 : Int) * 132182002421875000 * (345994443710149963 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P07AtanReduced - ((q11EdgeS004G035082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P07AtanReduced * ((q11EdgeS004G035082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (31078875310924926) (345994443710149963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082P07AtanRatio = N3.frac (31078875310924926) (345994443710149963) := rfl
  have hInt35 : (345994443710149963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (345994443710149963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (31078875310924926 : Int) * 345994443710149963 = (31078875310924926 : Int) * 345994443710149963 := rfl
  have hBridge38 : ((q11EdgeS004G035082P07AtanReduced - ((q11EdgeS004G035082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P07AtanReduced * ((q11EdgeS004G035082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082P07AtanDown_exact : rdn q11EdgeS004G035082P07AtanRatio = q11EdgeS004G035082P07AtanDown := by
  have hBridge1 : q11EdgeS004G035082P07AtanRatio = N3.frac (31078875310924926) (345994443710149963) := rfl
  have hInt2 : 0 < (345994443710149963 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (98763391735 : Int) * 345994443710149963 ≤ (31078875310924926 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283455911027588771 rfl
  have hInt4 : (31078875310924926 : Int) * 1099511627776 < ((98763391735 : Int)+1) * 345994443710149963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62538532682561191 rfl
  have hBridge5 : (rdn q11EdgeS004G035082P07AtanRatio) = N3.frac (98763391735) 1099511627776 := root129_rdn_cert (98763391735 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98763391735 : Int) * 1099511627776 = (98763391735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082P07AtanRatio) = q11EdgeS004G035082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082P07AtanUp_exact : rup q11EdgeS004G035082P07AtanRatio = q11EdgeS004G035082P07AtanUp := by
  have hBridge1 : q11EdgeS004G035082P07AtanRatio = N3.frac (31078875310924926) (345994443710149963) := rfl
  have hInt2 : 0 < (345994443710149963 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((98763391736 : Int)-1) * 345994443710149963 < (31078875310924926 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283455911027588770 rfl
  have hInt4 : (31078875310924926 : Int) * 1099511627776 ≤ (98763391736 : Int) * 345994443710149963 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62538532682561192 rfl
  have hBridge5 : (rup q11EdgeS004G035082P07AtanRatio) = N3.frac (98763391736) 1099511627776 := root129_rup_cert (98763391736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P07AtanUp = N3.frac (12345423967) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98763391736 : Int) * 137438953472 = (12345423967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082P07AtanRatio) = q11EdgeS004G035082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082P07AtanH0 : Rat := ((1784709478688607784226568342084936805193487248509076521890133098982746017012178658011083537240673622187827372302436204128593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G035082P07AtanH1 : Rat := ((491038026671111676942764654919145811600553288888122620949418302949609452425161991587650906192367871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G035082P07AtanH2 : Rat := ((1217412391101284233638228841319801643440762607584227554717549579553374155893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G035082P07AtanH3 : Rat := ((143786663475130588320849799652990797471154875824799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G035082P07AtanH4 : Rat := ((13210396147837911324975911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G035082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P07AtanP1 : Rat := ((9754207547001066310225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G035082P07AtanP2 : Rat := ((95144564869972559231488277673167495939550625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G035082P07AtanP3 : Rat := ((928059832710818864561061505657019942381107099872624863813342640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G035082P07AtanP4 : Rat := ((9052488224296416436940508316434291465523635999500430070655368260571157196624126937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G035082P07AtanP5 : Rat := ((88299848956570386735015215172457197674342851993738301312977781726803681349461809389117577277582445713369140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G035082P07AtanP6 : Rat := ((861295053091233096559202447579318655179014861431081133413244472349571319940156634453596704876949022968441384106423969808847900390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G035082P07AtanH6_exact : hsum (-q11EdgeS004G035082P07AtanDown ^ 2) 6 0 = q11EdgeS004G035082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98763391735 : Int) * (98763391735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07AtanDown ^ 2) = (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) := pow_two q11EdgeS004G035082P07AtanDown
  have hBridge8 : (q11EdgeS004G035082P07AtanDown ^ 2) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P07AtanDown ^ 2)) = N3.frac (-9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082P07AtanH5_exact : hsum (-q11EdgeS004G035082P07AtanDown ^ 2) 5 1 = q11EdgeS004G035082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98763391735 : Int) * (98763391735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07AtanDown ^ 2) = (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) := pow_two q11EdgeS004G035082P07AtanDown
  have hBridge8 : (q11EdgeS004G035082P07AtanDown ^ 2) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P07AtanDown ^ 2)) = N3.frac (-9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9754207547001066310225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH6)) = q11EdgeS004G035082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P07AtanDown ^ 2) 5 0 q11EdgeS004G035082P07AtanH6 q11EdgeS004G035082P07AtanH5 q11EdgeS004G035082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1dd0a71d540ef33d : q11EdgeS004G035082P07AtanH4 = N3.frac (13210396147837911324975911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanH4_exact : hsum (-q11EdgeS004G035082P07AtanDown ^ 2) 4 2 = q11EdgeS004G035082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98763391735 : Int) * (98763391735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07AtanDown ^ 2) = (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) := pow_two q11EdgeS004G035082P07AtanDown
  have hBridge8 : (q11EdgeS004G035082P07AtanDown ^ 2) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P07AtanDown ^ 2)) = N3.frac (-9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P07AtanH4 = N3.frac (13210396147837911324975911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1dd0a71d540ef33d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9754207547001066310225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9754207547001066310225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH5) = N3.frac (-9754207547001066310225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9754207547001066310225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13210396147837911324975911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH5)) = N3.frac (13210396147837911324975911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13210396147837911324975911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13210396147837911324975911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH5)) = q11EdgeS004G035082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P07AtanDown ^ 2) 4 1 q11EdgeS004G035082P07AtanH5 q11EdgeS004G035082P07AtanH4 q11EdgeS004G035082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8a75e4373d1d629e : q11EdgeS004G035082P07AtanH3 = N3.frac (143786663475130588320849799652990797471154875824799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanH3_exact : hsum (-q11EdgeS004G035082P07AtanDown ^ 2) 3 3 = q11EdgeS004G035082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98763391735 : Int) * (98763391735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07AtanDown ^ 2) = (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) := pow_two q11EdgeS004G035082P07AtanDown
  have hBridge8 : (q11EdgeS004G035082P07AtanDown ^ 2) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P07AtanDown ^ 2)) = N3.frac (-9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P07AtanH3 = N3.frac (143786663475130588320849799652990797471154875824799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a75e4373d1d629e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P07AtanH4 = N3.frac (13210396147837911324975911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1dd0a71d540ef33d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9754207547001066310225 : Int) * (13210396147837911324975911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-128856945804114368759285540845888782111777989975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH4) = N3.frac (-128856945804114368759285540845888782111777989975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-128856945804114368759285540845888782111777989975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143786663475130588320849799652990797471154875824799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH4)) = N3.frac (143786663475130588320849799652990797471154875824799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143786663475130588320849799652990797471154875824799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143786663475130588320849799652990797471154875824799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH4)) = q11EdgeS004G035082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P07AtanDown ^ 2) 3 2 q11EdgeS004G035082P07AtanH4 q11EdgeS004G035082P07AtanH3 q11EdgeS004G035082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a169df58642d96d : q11EdgeS004G035082P07AtanH2 = N3.frac (1217412391101284233638228841319801643440762607584227554717549579553374155893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanH2_exact : hsum (-q11EdgeS004G035082P07AtanDown ^ 2) 2 4 = q11EdgeS004G035082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98763391735 : Int) * (98763391735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07AtanDown ^ 2) = (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) := pow_two q11EdgeS004G035082P07AtanDown
  have hBridge8 : (q11EdgeS004G035082P07AtanDown ^ 2) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P07AtanDown ^ 2)) = N3.frac (-9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P07AtanH2 = N3.frac (1217412391101284233638228841319801643440762607584227554717549579553374155893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a169df58642d96d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P07AtanH3 = N3.frac (143786663475130588320849799652990797471154875824799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a75e4373d1d629e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9754207547001066310225 : Int) * (143786663475130588320849799652990797471154875824799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1402524958027221352599265339008177605536746590115276652144703588482269775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH3) = N3.frac (-1402524958027221352599265339008177605536746590115276652144703588482269775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1402524958027221352599265339008177605536746590115276652144703588482269775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217412391101284233638228841319801643440762607584227554717549579553374155893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH3)) = N3.frac (1217412391101284233638228841319801643440762607584227554717549579553374155893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217412391101284233638228841319801643440762607584227554717549579553374155893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217412391101284233638228841319801643440762607584227554717549579553374155893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH3)) = q11EdgeS004G035082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P07AtanDown ^ 2) 2 3 q11EdgeS004G035082P07AtanH3 q11EdgeS004G035082P07AtanH2 q11EdgeS004G035082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b626aff5f01c1fba : q11EdgeS004G035082P07AtanH1 = N3.frac (491038026671111676942764654919145811600553288888122620949418302949609452425161991587650906192367871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanH1_exact : hsum (-q11EdgeS004G035082P07AtanDown ^ 2) 1 5 = q11EdgeS004G035082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98763391735 : Int) * (98763391735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07AtanDown ^ 2) = (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) := pow_two q11EdgeS004G035082P07AtanDown
  have hBridge8 : (q11EdgeS004G035082P07AtanDown ^ 2) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P07AtanDown ^ 2)) = N3.frac (-9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P07AtanH1 = N3.frac (491038026671111676942764654919145811600553288888122620949418302949609452425161991587650906192367871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b626aff5f01c1fba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P07AtanH2 = N3.frac (1217412391101284233638228841319801643440762607584227554717549579553374155893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a169df58642d96d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9754207547001066310225 : Int) * (1217412391101284233638228841319801643440762607584227554717549579553374155893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2374978626618552090485359206020726872671455776264168908348308457323304230165975467653335889981185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH2) = N3.frac (-2374978626618552090485359206020726872671455776264168908348308457323304230165975467653335889981185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2374978626618552090485359206020726872671455776264168908348308457323304230165975467653335889981185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491038026671111676942764654919145811600553288888122620949418302949609452425161991587650906192367871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH2)) = N3.frac (491038026671111676942764654919145811600553288888122620949418302949609452425161991587650906192367871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491038026671111676942764654919145811600553288888122620949418302949609452425161991587650906192367871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491038026671111676942764654919145811600553288888122620949418302949609452425161991587650906192367871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH2)) = q11EdgeS004G035082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P07AtanDown ^ 2) 1 4 q11EdgeS004G035082P07AtanH2 q11EdgeS004G035082P07AtanH1 q11EdgeS004G035082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2286c627a9c76f26 : q11EdgeS004G035082P07AtanH0 = N3.frac (1784709478688607784226568342084936805193487248509076521890133098982746017012178658011083537240673622187827372302436204128593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanH0_exact : hsum (-q11EdgeS004G035082P07AtanDown ^ 2) 0 6 = q11EdgeS004G035082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98763391735 : Int) * (98763391735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P07AtanDown ^ 2) = (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) := pow_two q11EdgeS004G035082P07AtanDown
  have hBridge8 : (q11EdgeS004G035082P07AtanDown ^ 2) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P07AtanDown ^ 2)) = N3.frac (-9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P07AtanH0 = N3.frac (1784709478688607784226568342084936805193487248509076521890133098982746017012178658011083537240673622187827372302436204128593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2286c627a9c76f26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P07AtanH1 = N3.frac (491038026671111676942764654919145811600553288888122620949418302949609452425161991587650906192367871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b626aff5f01c1fba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9754207547001066310225 : Int) * (491038026671111676942764654919145811600553288888122620949418302949609452425161991587650906192367871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4789686825619868404983644113150423716998865921575372501513835099922785045492289867260692582461894997253525874677808780975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH1) = N3.frac (-4789686825619868404983644113150423716998865921575372501513835099922785045492289867260692582461894997253525874677808780975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4789686825619868404983644113150423716998865921575372501513835099922785045492289867260692582461894997253525874677808780975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1784709478688607784226568342084936805193487248509076521890133098982746017012178658011083537240673622187827372302436204128593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH1)) = N3.frac (1784709478688607784226568342084936805193487248509076521890133098982746017012178658011083537240673622187827372302436204128593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1784709478688607784226568342084936805193487248509076521890133098982746017012178658011083537240673622187827372302436204128593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1784709478688607784226568342084936805193487248509076521890133098982746017012178658011083537240673622187827372302436204128593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P07AtanDown ^ 2)) * q11EdgeS004G035082P07AtanH1)) = q11EdgeS004G035082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P07AtanDown ^ 2) 0 5 q11EdgeS004G035082P07AtanH1 q11EdgeS004G035082P07AtanH0 q11EdgeS004G035082P07AtanH1_exact hBridge33
theorem q11EdgeS004G035082P07AtanP0_exact : (q11EdgeS004G035082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G035082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4f51410534e7ab98 : q11EdgeS004G035082P07AtanP1 = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanP1_exact : (q11EdgeS004G035082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G035082P07AtanP1 = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f51410534e7ab98
  have hBridge2 : q11EdgeS004G035082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98763391735 : Int) * (98763391735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P07AtanDown ^ 2) = (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) := pow_two q11EdgeS004G035082P07AtanDown
  have hBridge10 : (q11EdgeS004G035082P07AtanDown ^ 2) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9754207547001066310225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P07AtanP0 * (q11EdgeS004G035082P07AtanDown ^ 2)) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9754207547001066310225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9754207547001066310225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P07AtanP0 * (q11EdgeS004G035082P07AtanDown ^ 2)) = q11EdgeS004G035082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P07AtanDown ^ 2) 0 q11EdgeS004G035082P07AtanP0 q11EdgeS004G035082P07AtanP1 q11EdgeS004G035082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_469b2ecf07f6ee30 : q11EdgeS004G035082P07AtanP2 = N3.frac (95144564869972559231488277673167495939550625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanP2_exact : (q11EdgeS004G035082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G035082P07AtanP2 = N3.frac (95144564869972559231488277673167495939550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_469b2ecf07f6ee30
  have hBridge2 : q11EdgeS004G035082P07AtanP1 = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f51410534e7ab98
  have hBridge3 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98763391735 : Int) * (98763391735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P07AtanDown ^ 2) = (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) := pow_two q11EdgeS004G035082P07AtanDown
  have hBridge10 : (q11EdgeS004G035082P07AtanDown ^ 2) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9754207547001066310225 : Int) * (9754207547001066310225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (95144564869972559231488277673167495939550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P07AtanP1 * (q11EdgeS004G035082P07AtanDown ^ 2)) = N3.frac (95144564869972559231488277673167495939550625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95144564869972559231488277673167495939550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (95144564869972559231488277673167495939550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P07AtanP1 * (q11EdgeS004G035082P07AtanDown ^ 2)) = q11EdgeS004G035082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P07AtanDown ^ 2) 1 q11EdgeS004G035082P07AtanP1 q11EdgeS004G035082P07AtanP2 q11EdgeS004G035082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f667df7f4024bfd0 : q11EdgeS004G035082P07AtanP3 = N3.frac (928059832710818864561061505657019942381107099872624863813342640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanP3_exact : (q11EdgeS004G035082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G035082P07AtanP3 = N3.frac (928059832710818864561061505657019942381107099872624863813342640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f667df7f4024bfd0
  have hBridge2 : q11EdgeS004G035082P07AtanP2 = N3.frac (95144564869972559231488277673167495939550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_469b2ecf07f6ee30
  have hBridge3 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98763391735 : Int) * (98763391735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P07AtanDown ^ 2) = (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) := pow_two q11EdgeS004G035082P07AtanDown
  have hBridge10 : (q11EdgeS004G035082P07AtanDown ^ 2) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95144564869972559231488277673167495939550625 : Int) * (9754207547001066310225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (928059832710818864561061505657019942381107099872624863813342640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P07AtanP2 * (q11EdgeS004G035082P07AtanDown ^ 2)) = N3.frac (928059832710818864561061505657019942381107099872624863813342640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (928059832710818864561061505657019942381107099872624863813342640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (928059832710818864561061505657019942381107099872624863813342640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P07AtanP2 * (q11EdgeS004G035082P07AtanDown ^ 2)) = q11EdgeS004G035082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P07AtanDown ^ 2) 2 q11EdgeS004G035082P07AtanP2 q11EdgeS004G035082P07AtanP3 q11EdgeS004G035082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_38908c94da75976e : q11EdgeS004G035082P07AtanP4 = N3.frac (9052488224296416436940508316434291465523635999500430070655368260571157196624126937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanP4_exact : (q11EdgeS004G035082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G035082P07AtanP4 = N3.frac (9052488224296416436940508316434291465523635999500430070655368260571157196624126937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38908c94da75976e
  have hBridge2 : q11EdgeS004G035082P07AtanP3 = N3.frac (928059832710818864561061505657019942381107099872624863813342640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f667df7f4024bfd0
  have hBridge3 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98763391735 : Int) * (98763391735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P07AtanDown ^ 2) = (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) := pow_two q11EdgeS004G035082P07AtanDown
  have hBridge10 : (q11EdgeS004G035082P07AtanDown ^ 2) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (928059832710818864561061505657019942381107099872624863813342640625 : Int) * (9754207547001066310225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9052488224296416436940508316434291465523635999500430070655368260571157196624126937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P07AtanP3 * (q11EdgeS004G035082P07AtanDown ^ 2)) = N3.frac (9052488224296416436940508316434291465523635999500430070655368260571157196624126937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9052488224296416436940508316434291465523635999500430070655368260571157196624126937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9052488224296416436940508316434291465523635999500430070655368260571157196624126937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P07AtanP3 * (q11EdgeS004G035082P07AtanDown ^ 2)) = q11EdgeS004G035082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P07AtanDown ^ 2) 3 q11EdgeS004G035082P07AtanP3 q11EdgeS004G035082P07AtanP4 q11EdgeS004G035082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_57553775b1668d65 : q11EdgeS004G035082P07AtanP5 = N3.frac (88299848956570386735015215172457197674342851993738301312977781726803681349461809389117577277582445713369140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanP5_exact : (q11EdgeS004G035082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G035082P07AtanP5 = N3.frac (88299848956570386735015215172457197674342851993738301312977781726803681349461809389117577277582445713369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57553775b1668d65
  have hBridge2 : q11EdgeS004G035082P07AtanP4 = N3.frac (9052488224296416436940508316434291465523635999500430070655368260571157196624126937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38908c94da75976e
  have hBridge3 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98763391735 : Int) * (98763391735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P07AtanDown ^ 2) = (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) := pow_two q11EdgeS004G035082P07AtanDown
  have hBridge10 : (q11EdgeS004G035082P07AtanDown ^ 2) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9052488224296416436940508316434291465523635999500430070655368260571157196624126937890625 : Int) * (9754207547001066310225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (88299848956570386735015215172457197674342851993738301312977781726803681349461809389117577277582445713369140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P07AtanP4 * (q11EdgeS004G035082P07AtanDown ^ 2)) = N3.frac (88299848956570386735015215172457197674342851993738301312977781726803681349461809389117577277582445713369140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88299848956570386735015215172457197674342851993738301312977781726803681349461809389117577277582445713369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (88299848956570386735015215172457197674342851993738301312977781726803681349461809389117577277582445713369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P07AtanP4 * (q11EdgeS004G035082P07AtanDown ^ 2)) = q11EdgeS004G035082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P07AtanDown ^ 2) 4 q11EdgeS004G035082P07AtanP4 q11EdgeS004G035082P07AtanP5 q11EdgeS004G035082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f7e017a25da4298c : q11EdgeS004G035082P07AtanP6 = N3.frac (861295053091233096559202447579318655179014861431081133413244472349571319940156634453596704876949022968441384106423969808847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanP6_exact : (q11EdgeS004G035082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G035082P07AtanP6 = N3.frac (861295053091233096559202447579318655179014861431081133413244472349571319940156634453596704876949022968441384106423969808847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f7e017a25da4298c
  have hBridge2 : q11EdgeS004G035082P07AtanP5 = N3.frac (88299848956570386735015215172457197674342851993738301312977781726803681349461809389117577277582445713369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57553775b1668d65
  have hBridge3 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98763391735 : Int) * (98763391735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9754207547001066310225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P07AtanDown ^ 2) = (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanDown) := pow_two q11EdgeS004G035082P07AtanDown
  have hBridge10 : (q11EdgeS004G035082P07AtanDown ^ 2) = N3.frac (9754207547001066310225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88299848956570386735015215172457197674342851993738301312977781726803681349461809389117577277582445713369140625 : Int) * (9754207547001066310225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (861295053091233096559202447579318655179014861431081133413244472349571319940156634453596704876949022968441384106423969808847900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P07AtanP5 * (q11EdgeS004G035082P07AtanDown ^ 2)) = N3.frac (861295053091233096559202447579318655179014861431081133413244472349571319940156634453596704876949022968441384106423969808847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (861295053091233096559202447579318655179014861431081133413244472349571319940156634453596704876949022968441384106423969808847900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (861295053091233096559202447579318655179014861431081133413244472349571319940156634453596704876949022968441384106423969808847900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P07AtanP5 * (q11EdgeS004G035082P07AtanDown ^ 2)) = q11EdgeS004G035082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P07AtanDown ^ 2) 5 q11EdgeS004G035082P07AtanP5 q11EdgeS004G035082P07AtanP6 q11EdgeS004G035082P07AtanP5_exact hBridge19
def q11EdgeS004G035082P07AtanSeries : QI := ⟨((2770170701688965645903201171349237649257369443483608032359347375443550943055979206757355432266187520639839553942198517567244217128929163490554223013914868338365 : Rat) / (9009 * 2 ^ 520)), ((2770170701717207377880126769130489866299018012344541765092413014329276918150427718698531671736985236802232798790016700346616760652490126234190792993404763877699 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G035082P07AtanShifted : QI := ⟨((8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G035082P07AtanPositive : QI := ⟨((8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G035082P07AtanValue : QI := ⟨((608284983709 : Rat) / 1099511627776), ((608284983711 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_79581426be39842f : q11EdgeS004G035082P07AtanSeries.lo = N3.frac (2770170701688965645903201171349237649257369443483608032359347375443550943055979206757355432266187520639839553942198517567244217128929163490554223013914868338365) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30511849c7fbce1b : q11EdgeS004G035082P07AtanSeries.hi = N3.frac (2770170701717207377880126769130489866299018012344541765092413014329276918150427718698531671736985236802232798790016700346616760652490126234190792993404763877699) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanSeries_exact : atser q11EdgeS004G035082P07AtanRatio = q11EdgeS004G035082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082P07AtanRatio q11EdgeS004G035082P07AtanDown q11EdgeS004G035082P07AtanUp q11EdgeS004G035082P07AtanH0 q11EdgeS004G035082P07AtanP6 q11EdgeS004G035082P07AtanSeries
    q11EdgeS004G035082P07AtanDown_exact q11EdgeS004G035082P07AtanUp_exact q11EdgeS004G035082P07AtanH0_exact q11EdgeS004G035082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P07AtanDown = N3.frac (98763391735) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082P07AtanUp = N3.frac (12345423967) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G035082P07AtanH0 = N3.frac (1784709478688607784226568342084936805193487248509076521890133098982746017012178658011083537240673622187827372302436204128593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2286c627a9c76f26
  have hBridge7 : q11EdgeS004G035082P07AtanP6 = N3.frac (861295053091233096559202447579318655179014861431081133413244472349571319940156634453596704876949022968441384106423969808847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f7e017a25da4298c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (98763391735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98763391735 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G035082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (98763391735 : Int) * (1784709478688607784226568342084936805193487248509076521890133098982746017012178658011083537240673622187827372302436204128593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (176263961376890604675338923164084100334043763595229219234526517886122474884184775066955239360310109923417782519261195723198654773378855 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanH0) = N3.frac (176263961376890604675338923164084100334043763595229219234526517886122474884184775066955239360310109923417782519261195723198654773378855) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (98763391735 : Int) * (861295053091233096559202447579318655179014861431081133413244472349571319940156634453596704876949022968441384106423969808847900390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (85064420727867077009673591949447050825838431310904608683860061459984088130570706445799769043467301327057688960888353460225058255311556396484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanP6) = N3.frac (85064420727867077009673591949447050825838431310904608683860061459984088130570706445799769043467301327057688960888353460225058255311556396484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (85064420727867077009673591949447050825838431310904608683860061459984088130570706445799769043467301327057688960888353460225058255311556396484375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (85064420727867077009673591949447050825838431310904608683860061459984088130570706445799769043467301327057688960888353460225058255311556396484375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanP6) / (13 : Rat)) = N3.frac (85064420727867077009673591949447050825838431310904608683860061459984088130570706445799769043467301327057688960888353460225058255311556396484375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((176263961376890604675338923164084100334043763595229219234526517886122474884184775066955239360310109923417782519261195723198654773378855 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (85064420727867077009673591949447050825838431310904608683860061459984088130570706445799769043467301327057688960888353460225058255311556396484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2770170701688965645903201171349237649257369443483608032359347375443550943055979206757355432266187520639839553942198517567244217128929163490554223013914868338365 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanH0) - ((q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanP6) / (13 : Rat))) = N3.frac (2770170701688965645903201171349237649257369443483608032359347375443550943055979206757355432266187520639839553942198517567244217128929163490554223013914868338365) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((176263961376890604675338923164084100334043763595229219234526517886122474884184775066955239360310109923417782519261195723198654773378855 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (85064420727867077009673591949447050825838431310904608683860061459984088130570706445799769043467301327057688960888353460225058255311556396484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2770170701689083545190329995117973056855811377096052644425144289231186773101162744703504403265321399119733799621837819524144008386825035421296084831080395682115 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanH0) + ((q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanP6) / (13 : Rat))) = N3.frac (2770170701689083545190329995117973056855811377096052644425144289231186773101162744703504403265321399119733799621837819524144008386825035421296084831080395682115) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12345423967 : Int) * 1099511627776 - (98763391735 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G035082P07AtanUp - q11EdgeS004G035082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2770170701689083545190329995117973056855811377096052644425144289231186773101162744703504403265321399119733799621837819524144008386825035421296084831080395682115 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2770170701717207377880126769130489866299018012344541765092413014329276918150427718698531671736985236802232798790016700346616760652490126234190792993404763877699 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanH0) + ((q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P07AtanUp - q11EdgeS004G035082P07AtanDown)) = N3.frac (2770170701717207377880126769130489866299018012344541765092413014329276918150427718698531671736985236802232798790016700346616760652490126234190792993404763877699) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G035082P07AtanSeries.lo = N3.frac (2770170701688965645903201171349237649257369443483608032359347375443550943055979206757355432266187520639839553942198517567244217128929163490554223013914868338365) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79581426be39842f
  have hBridge52 : q11EdgeS004G035082P07AtanSeries.hi = N3.frac (2770170701717207377880126769130489866299018012344541765092413014329276918150427718698531671736985236802232798790016700346616760652490126234190792993404763877699) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30511849c7fbce1b
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2770170701688965645903201171349237649257369443483608032359347375443550943055979206757355432266187520639839553942198517567244217128929163490554223013914868338365 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2770170701688965645903201171349237649257369443483608032359347375443550943055979206757355432266187520639839553942198517567244217128929163490554223013914868338365 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanH0) - ((q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanP6) / (13 : Rat))) = q11EdgeS004G035082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2770170701717207377880126769130489866299018012344541765092413014329276918150427718698531671736985236802232798790016700346616760652490126234190792993404763877699 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2770170701717207377880126769130489866299018012344541765092413014329276918150427718698531671736985236802232798790016700346616760652490126234190792993404763877699 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanH0) + ((q11EdgeS004G035082P07AtanDown * q11EdgeS004G035082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P07AtanUp - q11EdgeS004G035082P07AtanDown)) = q11EdgeS004G035082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_22d713c74c8d2330 : q11EdgeS004G035082P07AtanShifted.lo = N3.frac (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f884ad0191639f8 : q11EdgeS004G035082P07AtanShifted.hi = N3.frac (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanShifted_exact : atanS q11EdgeS004G035082P07AtanReduced = q11EdgeS004G035082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082P07AtanReduced q11EdgeS004G035082P07AtanRatio q11EdgeS004G035082P07AtanIndex q11EdgeS004G035082P07AtanSeries q11EdgeS004G035082P07AtanShifted
    q11EdgeS004G035082P07AtanIndex_exact q11EdgeS004G035082P07AtanRatio_exact q11EdgeS004G035082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082P07AtanSeries.lo = N3.frac (2770170701688965645903201171349237649257369443483608032359347375443550943055979206757355432266187520639839553942198517567244217128929163490554223013914868338365) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79581426be39842f
  have hBridge9 : q11EdgeS004G035082P07AtanSeries.hi = N3.frac (2770170701717207377880126769130489866299018012344541765092413014329276918150427718698531671736985236802232798790016700346616760652490126234190792993404763877699) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30511849c7fbce1b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2770170701688965645903201171349237649257369443483608032359347375443550943055979206757355432266187520639839553942198517567244217128929163490554223013914868338365 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G035082P07AtanSeries.lo) = N3.frac (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2770170701717207377880126769130489866299018012344541765092413014329276918150427718698531671736985236802232798790016700346616760652490126234190792993404763877699 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G035082P07AtanSeries.hi) = N3.frac (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082P07AtanShifted.lo = N3.frac (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22d713c74c8d2330
  have hBridge21 : q11EdgeS004G035082P07AtanShifted.hi = N3.frac (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f884ad0191639f8
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G035082P07AtanSeries.lo) = q11EdgeS004G035082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G035082P07AtanSeries.hi) = q11EdgeS004G035082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7b082bc68ccd2e5f : q11EdgeS004G035082P07AtanPositive.lo = N3.frac (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c03a995f580985e2 : q11EdgeS004G035082P07AtanPositive.hi = N3.frac (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P07AtanPositive_exact : atanP q11EdgeS004G035082P07AtanMagnitude = q11EdgeS004G035082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082P07AtanMagnitude q11EdgeS004G035082P07AtanReduced q11EdgeS004G035082P07AtanShifted q11EdgeS004G035082P07AtanPositive
    q11EdgeS004G035082P07AtanReduced_exact q11EdgeS004G035082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P07AtanMagnitude = N3.frac (81630438866399963) (132182002421875000) := rfl
  have hInt5 : 0 < (132182002421875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132182002421874999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (81630438866399963 : Int) * 1 ≤ (1 : Int) * 132182002421875000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50551563555475037 rfl
  have hBridge8 : q11EdgeS004G035082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P07AtanShifted.lo = N3.frac (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22d713c74c8d2330
  have hBridge10 : q11EdgeS004G035082P07AtanShifted.hi = N3.frac (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f884ad0191639f8
  have hBridge11 : q11EdgeS004G035082P07AtanPositive.lo = N3.frac (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b082bc68ccd2e5f
  have hBridge12 : q11EdgeS004G035082P07AtanPositive.hi = N3.frac (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c03a995f580985e2
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G035082P07AtanShifted.lo = q11EdgeS004G035082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G035082P07AtanShifted.hi = q11EdgeS004G035082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G035082P07AtanValue_exact : atanI q11EdgeS004G035082P07AtanArgument = q11EdgeS004G035082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082P07AtanArgument q11EdgeS004G035082P07AtanMagnitude q11EdgeS004G035082P07AtanPositive q11EdgeS004G035082P07AtanValue
    q11EdgeS004G035082P07AtanMagnitude_exact q11EdgeS004G035082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P07AtanArgument = N3.frac (81630438866399963) (132182002421875000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132182002421875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132182002421874999 rfl
  have hInt7 : (0 : Int) * 132182002421875000 ≤ (81630438866399963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81630438866399963 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P07AtanPositive.lo = N3.frac (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b082bc68ccd2e5f
  have hBridge10 : q11EdgeS004G035082P07AtanPositive.hi = N3.frac (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c03a995f580985e2
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (608284983709 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5269729325062562442090936866410209729939693672647020502598289520083925906549807263101328966726279475840666606871321582943833471488757642029641162030198124324392176848667148288 rfl
  have hInt13 : (8157398752955304880975719457204129954568793629854432828613072233099519831232787977282963827774780142644802210215497068211167928605559380408577629571924478101279388513216319713 : Int) * 1099511627776 < ((608284983709 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9475258668205608611383476122949710651220170423753964841629196447505108779355049269370361164155755800045502461781272756917185660622183110979077190496146067675607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS004G035082P07AtanPositive.lo) = N3.frac (608284983709) 1099511627776 := root129_rdn_cert (608284983709 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((608284983711 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1066308504545008989633909746095638157207651734004478674800618072370999086144875375200601107334953754234275608815170867104500054395908039597060084077901841926031576263406125055 rfl
  have hInt17 : (1631479750593754317641815194125734910105384754128158510577375170706209727041298832390594451531023805957509189558699399224801542145655627633216302775044935442012978733988376531 : Int) * 1099511627776 ≤ (608284983711 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1882689094108625221060972851776345919024321085275718394044879121146807851036095931293736918841453300942958204915348000867703772026280111004683586427366996473968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS004G035082P07AtanPositive.hi) = N3.frac (608284983711) 1099511627776 := root129_rup_cert (608284983711 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082P07AtanValue.lo = N3.frac (608284983709) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G035082P07AtanValue.hi = N3.frac (608284983711) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (608284983709 : Int) * 1099511627776 = (608284983709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082P07AtanPositive.lo) = q11EdgeS004G035082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (608284983711 : Int) * 1099511627776 = (608284983711 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082P07AtanPositive.hi) = q11EdgeS004G035082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082P07 : EV := ⟨⟨((41188271855 : Rat) / 1099511627776), ((41188272151 : Rat) / 1099511627776)⟩, ⟨((362041690955 : Rat) / 2199023255552), ((362041691901 : Rat) / 2199023255552)⟩, ⟨((608284983709 : Rat) / 1099511627776), ((608284983711 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G035082P07AtU_exact : edge q11EdgeS004G035082P07U q11EdgeS004G035082Y = q11EdgeS004G035082P07 := by
  refine q11Edge082_exact q11EdgeS004G035082P07U q11EdgeS004G035082Y q11EdgeS004G035082P07LogArgument q11EdgeS004G035082P07AtanArgument q11EdgeS004G035082P07LogValue q11EdgeS004G035082P07AtanValue q11EdgeS004G035082P07
    q11EdgeS004G035082P07LogArgument_exact q11EdgeS004G035082P07AtanArgument_exact q11EdgeS004G035082P07LogValue_exact q11EdgeS004G035082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P07U = N3.frac (81630438866399963) (131773470736825625) := rfl
  have hBridge5 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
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
  have hInt17 : 0 < (131773470736825625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131773470736825624 rfl
  have hInt18 : (0 : Int) * 131773470736825625 ≤ (81630438866399963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81630438866399963 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082P07LogValue.lo = N3.frac (362041690955) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G035082P07LogValue.hi = N3.frac (362041691901) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (362041690955 : Int) * (2199023255552 : Int) = (362041690955 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.lo) = N3.frac (362041690955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (362041691901 : Int) * (2199023255552 : Int) = (362041691901 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.hi) = N3.frac (362041691901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082P07AtanValue.lo = N3.frac (608284983709) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G035082P07AtanValue.hi = N3.frac (608284983711) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((362041690955 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1836981564597 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1836981564597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (131773470736825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81630438866399963 : Int) * (-1836981564597 : Int) * (289772926615080490101637120000 : Int) = (-149953611307539163084522909911 : Int) * 131773470736825625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.lo) - (1 : Rat))) = N3.frac (-149953611307539163084522909911) (289772926615080490101637120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (608284983709 : Int) * (28977292661508049010163712 : Int) = (16080865437962646584046875 : Int) * 210837553178921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082P07AtanValue.lo) = N3.frac (16080865437962646584046875) (28977292661508049010163712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-149953611307539163084522909911 : Int) * 28977292661508049010163712 + (16080865437962646584046875 : Int) * 289772926615080490101637120000) * (289772926615080490101637120000 : Int) = (10855043072087302755945840089 : Int) * 289772926615080490101637120000 * 28977292661508049010163712 := rfl
  have hBridge57 : ((q11EdgeS004G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P07AtanValue.lo)) = N3.frac (10855043072087302755945840089) (289772926615080490101637120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((362041691901 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1836981563651 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1836981563651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (131773470736825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (81630438866399963 : Int) * (-1836981563651 : Int) * (289772926615080490101637120000 : Int) = (-149953611230316767916908544913 : Int) * 131773470736825625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.hi) - (1 : Rat))) = N3.frac (-149953611230316767916908544913) (289772926615080490101637120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (608284983711 : Int) * (28977292661508049010163712 : Int) = (16080865438015519385015625 : Int) * 210837553178921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082P07AtanValue.hi) = N3.frac (16080865438015519385015625) (28977292661508049010163712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-149953611230316767916908544913 : Int) * 28977292661508049010163712 + (16080865438015519385015625 : Int) * 289772926615080490101637120000) * (289772926615080490101637120000 : Int) = (10855043149838425933247705087 : Int) * 289772926615080490101637120000 * 28977292661508049010163712 := rfl
  have hBridge77 : ((q11EdgeS004G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P07AtanValue.hi)) = N3.frac (10855043149838425933247705087) (289772926615080490101637120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (289772926615080490101637120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (41188271855 : Int) * 289772926615080490101637120000 ≤ (10855043072087302755945840089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128401794158475219632929112064 rfl
  have hInt80 : (10855043072087302755945840089 : Int) * 1099511627776 < ((41188271855 : Int)+1) * 289772926615080490101637120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161371132456605270468708007935 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P07AtanValue.lo))) = N3.frac (41188271855) 1099511627776 := root129_rdn_cert (41188271855 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (289772926615080490101637120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((41188272151 : Int)-1) * 289772926615080490101637120000 < (10855043149838425933247705087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133652448797185279321557696511 rfl
  have hInt84 : (10855043149838425933247705087 : Int) * 1099511627776 ≤ (41188272151 : Int) * 289772926615080490101637120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156120477817895210780079423488 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P07AtanValue.hi))) = N3.frac (41188272151) 1099511627776 := root129_rup_cert (41188272151 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082P07.g.lo = N3.frac (41188271855) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (41188271855 : Int) * 1099511627776 = (41188271855 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P07AtanValue.lo))) = q11EdgeS004G035082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082P07.g.hi = N3.frac (41188272151) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (41188272151 : Int) * 1099511627776 = (41188272151 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P07AtanValue.hi))) = q11EdgeS004G035082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082P07.l.lo = N3.frac (362041690955) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (362041690955 : Int) * 2199023255552 = (362041690955 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.lo) = q11EdgeS004G035082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082P07.l.hi = N3.frac (362041691901) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (362041691901 : Int) * 2199023255552 = (362041691901 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P07LogValue.hi) = q11EdgeS004G035082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082P07.a.lo = N3.frac (608284983709) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (608284983709 : Int) * 1099511627776 = (608284983709 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G035082P07AtanValue.lo = q11EdgeS004G035082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082P07.a.hi = N3.frac (608284983711) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (608284983711 : Int) * 1099511627776 = (608284983711 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G035082P07AtanValue.hi = q11EdgeS004G035082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082P07_exact : edge (q11EdgeS004G035082X - pinnedEdge 7) q11EdgeS004G035082Y = q11EdgeS004G035082P07 := by
  rw [q11EdgeS004G035082P07U_exact]
  exact q11EdgeS004G035082P07AtU_exact

end Li2Lean.P0.Q11Data
end
