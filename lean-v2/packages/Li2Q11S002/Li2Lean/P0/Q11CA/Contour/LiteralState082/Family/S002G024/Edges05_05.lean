/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G024.Coordinates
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
def q11EdgeS002G024082P05U : Rat := ((38119642538106492413 : Rat) / 25161292881285122500)
def q11EdgeS002G024082P05LogArgument : Rat := ((1474253047201700759433399469022026562569 : Rat) / 633090659457809381620007139840006250000)
def q11EdgeS002G024082P05AtanArgument : Rat := ((38119642538106492413 : Rat) / 4598467132500000000)
theorem q11EdgeS002G024082P05U_exact : q11EdgeS002G024082X - pinnedEdge 5 = q11EdgeS002G024082P05U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 32 - (28 : Int) * 50322585762570245000) * (25161292881285122500 : Int) = (38119642538106492413 : Int) * 50322585762570245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G024082X - pinnedEdge 5) = N3.frac (38119642538106492413) (25161292881285122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082P05U = N3.frac (38119642538106492413) (25161292881285122500) := rfl
  have hInt9 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38119642538106492413 : Int) * 25161292881285122500 = (38119642538106492413 : Int) * 25161292881285122500 := rfl
  have hBridge12 : (q11EdgeS002G024082X - pinnedEdge 5) = q11EdgeS002G024082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082P05LogArgument_exact : q11EdgeS002G024082P05U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082P05LogArgument := by
  have hBridge1 : q11EdgeS002G024082P05U = N3.frac (38119642538106492413) (25161292881285122500) := rfl
  have hInt2 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38119642538106492413 : Int) * (38119642538106492413 : Int) * (633090659457809381620007139840006250000 : Int) = (1453107147233017986877149469022026562569 : Int) * 25161292881285122500 * 25161292881285122500 := rfl
  have hBridge6 : (q11EdgeS002G024082P05U * q11EdgeS002G024082P05U) = N3.frac (1453107147233017986877149469022026562569) (633090659457809381620007139840006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05U ^ 2) = (q11EdgeS002G024082P05U * q11EdgeS002G024082P05U) := pow_two q11EdgeS002G024082P05U
  have hBridge8 : (q11EdgeS002G024082P05U ^ 2) = N3.frac (1453107147233017986877149469022026562569) (633090659457809381620007139840006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt10 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1839386853000000 : Int) * (1839386853000000 : Int) * (101294505513249501059201142374401 : Int) = (3383343994989243609000000000000 : Int) * 10064517152514049 * 10064517152514049 := rfl
  have hBridge14 : (q11EdgeS002G024082Y * q11EdgeS002G024082Y) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G024082Y ^ 2) = (q11EdgeS002G024082Y * q11EdgeS002G024082Y) := pow_two q11EdgeS002G024082Y
  have hBridge16 : (q11EdgeS002G024082Y ^ 2) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := hBridge15.trans hBridge14
  have hInt17 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1453107147233017986877149469022026562569 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 633090659457809381620007139840006250000) * (633090659457809381620007139840006250000 : Int) = (1474253047201700759433399469022026562569 : Int) * 633090659457809381620007139840006250000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082P05U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (1474253047201700759433399469022026562569) (633090659457809381620007139840006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082P05LogArgument = N3.frac (1474253047201700759433399469022026562569) (633090659457809381620007139840006250000) := rfl
  have hInt23 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1474253047201700759433399469022026562569 : Int) * 633090659457809381620007139840006250000 = (1474253047201700759433399469022026562569 : Int) * 633090659457809381620007139840006250000 := rfl
  have hBridge26 : ((q11EdgeS002G024082P05U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082P05AtanArgument_exact : q11EdgeS002G024082P05U / q11EdgeS002G024082Y = q11EdgeS002G024082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G024082P05U = N3.frac (38119642538106492413) (25161292881285122500) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4598467132500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38119642538106492413 : Int) * 10064517152514049 * (4598467132500000000 : Int) = (38119642538106492413 : Int) * 25161292881285122500 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082P05U / q11EdgeS002G024082Y) = N3.frac (38119642538106492413) (4598467132500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082P05AtanArgument = N3.frac (38119642538106492413) (4598467132500000000) := rfl
  have hInt10 : (4598467132500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4598467132500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (38119642538106492413 : Int) * 4598467132500000000 = (38119642538106492413 : Int) * 4598467132500000000 := rfl
  have hBridge13 : (q11EdgeS002G024082P05U / q11EdgeS002G024082Y) = q11EdgeS002G024082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082P05LogK : Int := 1
def q11EdgeS002G024082P05LogDown : Rat := ((1280194505689 : Rat) / 1099511627776)
def q11EdgeS002G024082P05LogUp : Rat := ((640097252845 : Rat) / 549755813888)
def q11EdgeS002G024082P05LogY : Rat := ((180682877913 : Rat) / 2379706133465)
theorem q11EdgeS002G024082P05LogK_exact : logRed q11EdgeS002G024082P05LogArgument = q11EdgeS002G024082P05LogK := by
  have hBridge1 : q11EdgeS002G024082P05LogArgument = N3.frac (1474253047201700759433399469022026562569) (633090659457809381620007139840006250000) := rfl
  have hInt2 : (633090659457809381620007139840006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (152153957863787532180660184652508129529 : Int) * 1474253047201700759433399469022026562569 + (-354314872085767540350828447614647957068 : Int) * 633090659457809381620007139840006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082P05LogArgument.num = (1474253047201700759433399469022026562569 : Int) ∧ q11EdgeS002G024082P05LogArgument.den = (633090659457809381620007139840006250000 : Nat) := N3.canonical hInt2 (152153957863787532180660184652508129529) (-354314872085767540350828447614647957068) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1474253047201700759433399469022026562569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1474253047201700759433399469022026562569 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1474253047201700759433399469022026562569 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 633090659457809381620007139840006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (633090659457809381620007139840006250000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 633090659457809381620007139840006250000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1474253047201700759433399469022026562569 : Int) * 1 * (2532362637831237526480028559360025000000 : Int) = (1474253047201700759433399469022026562569 : Int) * 633090659457809381620007139840006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082P05LogArgument / pow2z (2 : Int)) = N3.frac (1474253047201700759433399469022026562569) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1474253047201700759433399469022026562569 : Int) * 3 ≤ (4 : Int) * 2532362637831237526480028559360025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5706691409719847827619915830374020312293 rfl
  have hBridge42 : (q11EdgeS002G024082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1474253047201700759433399469022026562569 : Int) * 3 < (2 : Int) * 2532362637831237526480028559360025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641966134057372774659858711653970312292 rfl
  have hBridge46 : (q11EdgeS002G024082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G024082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1474253047201700759433399469022026562569 : Int) - (Nat.log2 633090659457809381620007139840006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS002G024082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS002G024082P05LogDown_exact : rdn (q11EdgeS002G024082P05LogArgument / pow2z q11EdgeS002G024082P05LogK) = q11EdgeS002G024082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G024082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P05LogArgument = N3.frac (1474253047201700759433399469022026562569) (633090659457809381620007139840006250000) := rfl
  have hInt10 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266181318915618763240014279680012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1474253047201700759433399469022026562569 : Int) * 1 * (1266181318915618763240014279680012500000 : Int) = (1474253047201700759433399469022026562569 : Int) * 633090659457809381620007139840006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P05LogArgument / pow2z q11EdgeS002G024082P05LogK) = N3.frac (1474253047201700759433399469022026562569) (1266181318915618763240014279680012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1266181318915618763240014279680012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1280194505689 : Int) * 1266181318915618763240014279680012500000 ≤ (1474253047201700759433399469022026562569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643535692648832805407513077709989816544 rfl
  have hInt18 : (1474253047201700759433399469022026562569 : Int) * 1099511627776 < ((1280194505689 : Int)+1) * 1266181318915618763240014279680012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 622645626266785957832501201970022683455 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082P05LogArgument / pow2z q11EdgeS002G024082P05LogK)) = N3.frac (1280194505689) 1099511627776 := root129_rdn_cert (1280194505689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P05LogDown = N3.frac (1280194505689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280194505689 : Int) * 1099511627776 = (1280194505689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082P05LogArgument / pow2z q11EdgeS002G024082P05LogK)) = q11EdgeS002G024082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P05LogUp_exact : rup (q11EdgeS002G024082P05LogArgument / pow2z q11EdgeS002G024082P05LogK) = q11EdgeS002G024082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G024082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P05LogArgument = N3.frac (1474253047201700759433399469022026562569) (633090659457809381620007139840006250000) := rfl
  have hInt10 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266181318915618763240014279680012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1474253047201700759433399469022026562569 : Int) * 1 * (1266181318915618763240014279680012500000 : Int) = (1474253047201700759433399469022026562569 : Int) * 633090659457809381620007139840006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P05LogArgument / pow2z q11EdgeS002G024082P05LogK) = N3.frac (1474253047201700759433399469022026562569) (1266181318915618763240014279680012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1266181318915618763240014279680012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1280194505690 : Int)-1) * 1266181318915618763240014279680012500000 < (1474253047201700759433399469022026562569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643535692648832805407513077709989816543 rfl
  have hInt18 : (1474253047201700759433399469022026562569 : Int) * 1099511627776 ≤ (1280194505690 : Int) * 1266181318915618763240014279680012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 622645626266785957832501201970022683456 rfl
  have hBridge19 : (rup (q11EdgeS002G024082P05LogArgument / pow2z q11EdgeS002G024082P05LogK)) = N3.frac (1280194505690) 1099511627776 := root129_rup_cert (1280194505690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P05LogUp = N3.frac (640097252845) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280194505690 : Int) * 549755813888 = (640097252845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082P05LogArgument / pow2z q11EdgeS002G024082P05LogK)) = q11EdgeS002G024082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P05LogY_exact : logCoordinate q11EdgeS002G024082P05LogDown = q11EdgeS002G024082P05LogY := by
  have hBridge1 : q11EdgeS002G024082P05LogDown = N3.frac (1280194505689) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1280194505689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (180682877913 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082P05LogDown - (1 : Rat)) = N3.frac (180682877913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1280194505689 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2379706133465 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082P05LogDown + (1 : Rat)) = N3.frac (2379706133465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180682877913 : Int) * 1099511627776 * (2379706133465 : Int) = (180682877913 : Int) * 1099511627776 * (2379706133465 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082P05LogDown - (1 : Rat)) / (q11EdgeS002G024082P05LogDown + (1 : Rat))) = N3.frac (180682877913) (2379706133465) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082P05LogDown = ((q11EdgeS002G024082P05LogDown - (1 : Rat)) / (q11EdgeS002G024082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082P05LogDown = N3.frac (180682877913) (2379706133465) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt23 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180682877913 : Int) * 2379706133465 = (180682877913 : Int) * 2379706133465 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082P05LogDown = q11EdgeS002G024082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082P05LogH0 : Rat := ((449325082942322648922030540330797829821625987696352289640282509020883206688899780360578138006992513940371058460234818489787868 : Rat) / 448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125)
def q11EdgeS002G024082P05LogH1 : Rat := ((79466328471033230252061370742461828005767848057870473033555157895543925970009603226540784937616756141 : Rat) / 237573841171226995298311617775535316252520713967826777094834795672042352924763131739876748070402734375)
def q11EdgeS002G024082P05LogH2 : Rat := ((2808363792619479456760737495057834743583747740900530772493666590798743115488 : Rat) / 13983977126581593451629991521731868002796124315267499470583889803674080828125)
def q11EdgeS002G024082P05LogH3 : Rat := ((354354596478404190550251561678086275470336834845527 : Rat) / 2469357930730474900977546406556632764529226568798125)
def q11EdgeS002G024082P05LogH4 : Rat := ((62586830819498660891088596 : Rat) / 560637126883443098897716275)
def q11EdgeS002G024082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P05LogP1 : Rat := ((32646302370924063235569 : Rat) / 5663001281650940392906225)
def q11EdgeS002G024082P05LogP2 : Rat := ((1065781058493802112495626118860390249186753761 : Rat) / 32069583515980193519188914370865360578301643750625)
def q11EdgeS002G024082P05LogP3 : Rat := ((34793810696792169628796902008591375487905047868998243421325339725009 : Rat) / 181610092553007707164025863918595688348001614483993499617972594852910140625)
def q11EdgeS002G024082P05LogP4 : Rat := ((1135889264644169240040287376968063940899176852049982538290724692068303826891829945247645121 : Rat) / 1028458186888428551074942068292360676417838588605310723354263184727456073267372864674791117187890625)
def q11EdgeS002G024082P05LogP5 : Rat := ((37082584393460132976943515833615241029562034370537454851373156138529865919473255700202576402398099835489136508849 : Rat) / 5824160030473573265075148321454108968077655823674164190404452502423598721393738212233065038380742183693206666264221181640625)
def q11EdgeS002G024082P05LogP6 : Rat := ((1210609262804209204623587530157169190208877364613307266747592291775129744746643318605627579352206825741975523182890212768246931740050081 : Rat) / 32982225717112025455353116656084269758905559026244836604764459396511851557804974872018061672417868114811331388762804076590614579327770480957275390625)
theorem q11EdgeS002G024082P05LogH6_exact : hsum (q11EdgeS002G024082P05LogY ^ 2) 6 0 = q11EdgeS002G024082P05LogH6 := by
  have hBridge1 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt2 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge6 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge8 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082P05LogH5_exact : hsum (q11EdgeS002G024082P05LogY ^ 2) 5 1 = q11EdgeS002G024082P05LogH5 := by
  have hBridge1 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt2 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge6 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge8 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32646302370924063235569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5663001281650940392906225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH6)) = q11EdgeS002G024082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P05LogY ^ 2) 5 0 q11EdgeS002G024082P05LogH6 q11EdgeS002G024082P05LogH5 q11EdgeS002G024082P05LogH6_exact hBridge32
theorem q11EdgeS002G024082P05LogH4_exact : hsum (q11EdgeS002G024082P05LogY ^ 2) 4 2 = q11EdgeS002G024082P05LogH4 := by
  have hBridge1 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt2 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge6 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge8 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P05LogH4 = N3.frac (62586830819498660891088596) (560637126883443098897716275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62293014098160344321968475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32646302370924063235569 : Int) * (1 : Int) * (62293014098160344321968475 : Int) = (32646302370924063235569 : Int) * 5663001281650940392906225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH5) = N3.frac (32646302370924063235569) (62293014098160344321968475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62293014098160344321968475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (560637126883443098897716275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62293014098160344321968475 + (32646302370924063235569 : Int) * 9) * (560637126883443098897716275 : Int) = (62586830819498660891088596 : Int) * 9 * 62293014098160344321968475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH5)) = N3.frac (62586830819498660891088596) (560637126883443098897716275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (560637126883443098897716275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (560637126883443098897716275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62586830819498660891088596 : Int) * 560637126883443098897716275 = (62586830819498660891088596 : Int) * 560637126883443098897716275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH5)) = q11EdgeS002G024082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P05LogY ^ 2) 4 1 q11EdgeS002G024082P05LogH5 q11EdgeS002G024082P05LogH4 q11EdgeS002G024082P05LogH5_exact hBridge32
theorem q11EdgeS002G024082P05LogH3_exact : hsum (q11EdgeS002G024082P05LogY ^ 2) 3 3 = q11EdgeS002G024082P05LogH3 := by
  have hBridge1 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt2 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge6 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge8 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P05LogH3 = N3.frac (354354596478404190550251561678086275470336834845527) (2469357930730474900977546406556632764529226568798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P05LogH4 = N3.frac (62586830819498660891088596) (560637126883443098897716275) := rfl
  have hInt19 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (560637126883443098897716275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (352765418675782128711078058079518966361318081256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32646302370924063235569 : Int) * (62586830819498660891088596 : Int) * (352765418675782128711078058079518966361318081256875 : Int) = (227025400374580262739071942652472729859821941236 : Int) * 5663001281650940392906225 * 560637126883443098897716275 := rfl
  have hBridge23 : ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH4) = N3.frac (227025400374580262739071942652472729859821941236) (352765418675782128711078058079518966361318081256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (352765418675782128711078058079518966361318081256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2469357930730474900977546406556632764529226568798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 352765418675782128711078058079518966361318081256875 + (227025400374580262739071942652472729859821941236 : Int) * 7) * (2469357930730474900977546406556632764529226568798125 : Int) = (354354596478404190550251561678086275470336834845527 : Int) * 7 * 352765418675782128711078058079518966361318081256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH4)) = N3.frac (354354596478404190550251561678086275470336834845527) (2469357930730474900977546406556632764529226568798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2469357930730474900977546406556632764529226568798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2469357930730474900977546406556632764529226568798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (354354596478404190550251561678086275470336834845527 : Int) * 2469357930730474900977546406556632764529226568798125 = (354354596478404190550251561678086275470336834845527 : Int) * 2469357930730474900977546406556632764529226568798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH4)) = q11EdgeS002G024082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P05LogY ^ 2) 3 2 q11EdgeS002G024082P05LogH4 q11EdgeS002G024082P05LogH3 q11EdgeS002G024082P05LogH4_exact hBridge32
theorem q11EdgeS002G024082P05LogH2_exact : hsum (q11EdgeS002G024082P05LogY ^ 2) 2 4 = q11EdgeS002G024082P05LogH2 := by
  have hBridge1 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt2 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge6 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge8 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P05LogH2 = N3.frac (2808363792619479456760737495057834743583747740900530772493666590798743115488) (13983977126581593451629991521731868002796124315267499470583889803674080828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P05LogH3 = N3.frac (354354596478404190550251561678086275470336834845527) (2469357930730474900977546406556632764529226568798125) := rfl
  have hInt19 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2469357930730474900977546406556632764529226568798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13983977126581593451629991521731868002796124315267499470583889803674080828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32646302370924063235569 : Int) * (354354596478404190550251561678086275470336834845527 : Int) * (13983977126581593451629991521731868002796124315267499470583889803674080828125 : Int) = (11568367303160766434739190711461143024522877847030878376888630063926949863 : Int) * 5663001281650940392906225 * 2469357930730474900977546406556632764529226568798125 := rfl
  have hBridge23 : ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH3) = N3.frac (11568367303160766434739190711461143024522877847030878376888630063926949863) (13983977126581593451629991521731868002796124315267499470583889803674080828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13983977126581593451629991521731868002796124315267499470583889803674080828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13983977126581593451629991521731868002796124315267499470583889803674080828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13983977126581593451629991521731868002796124315267499470583889803674080828125 + (11568367303160766434739190711461143024522877847030878376888630063926949863 : Int) * 5) * (13983977126581593451629991521731868002796124315267499470583889803674080828125 : Int) = (2808363792619479456760737495057834743583747740900530772493666590798743115488 : Int) * 5 * 13983977126581593451629991521731868002796124315267499470583889803674080828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH3)) = N3.frac (2808363792619479456760737495057834743583747740900530772493666590798743115488) (13983977126581593451629991521731868002796124315267499470583889803674080828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13983977126581593451629991521731868002796124315267499470583889803674080828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13983977126581593451629991521731868002796124315267499470583889803674080828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2808363792619479456760737495057834743583747740900530772493666590798743115488 : Int) * 13983977126581593451629991521731868002796124315267499470583889803674080828125 = (2808363792619479456760737495057834743583747740900530772493666590798743115488 : Int) * 13983977126581593451629991521731868002796124315267499470583889803674080828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH3)) = q11EdgeS002G024082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P05LogY ^ 2) 2 3 q11EdgeS002G024082P05LogH3 q11EdgeS002G024082P05LogH2 q11EdgeS002G024082P05LogH3_exact hBridge32
theorem q11EdgeS002G024082P05LogH1_exact : hsum (q11EdgeS002G024082P05LogY ^ 2) 1 5 = q11EdgeS002G024082P05LogH1 := by
  have hBridge1 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt2 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge6 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge8 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P05LogH1 = N3.frac (79466328471033230252061370742461828005767848057870473033555157895543925970009603226540784937616756141) (237573841171226995298311617775535316252520713967826777094834795672042352924763131739876748070402734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P05LogH2 = N3.frac (2808363792619479456760737495057834743583747740900530772493666590798743115488) (13983977126581593451629991521731868002796124315267499470583889803674080828125) := rfl
  have hInt19 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13983977126581593451629991521731868002796124315267499470583889803674080828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79191280390408998432770539258511772084173571322608925698278265224014117641587710579958916023467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32646302370924063235569 : Int) * (2808363792619479456760737495057834743583747740900530772493666590798743115488 : Int) * (79191280390408998432770539258511772084173571322608925698278265224014117641587710579958916023467578125 : Int) = (91682693541410606430277161316685307198092245087182445092297557176602776140630882193956304716392672 : Int) * 5663001281650940392906225 * 13983977126581593451629991521731868002796124315267499470583889803674080828125 := rfl
  have hBridge23 : ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH2) = N3.frac (91682693541410606430277161316685307198092245087182445092297557176602776140630882193956304716392672) (79191280390408998432770539258511772084173571322608925698278265224014117641587710579958916023467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79191280390408998432770539258511772084173571322608925698278265224014117641587710579958916023467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (237573841171226995298311617775535316252520713967826777094834795672042352924763131739876748070402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79191280390408998432770539258511772084173571322608925698278265224014117641587710579958916023467578125 + (91682693541410606430277161316685307198092245087182445092297557176602776140630882193956304716392672 : Int) * 3) * (237573841171226995298311617775535316252520713967826777094834795672042352924763131739876748070402734375 : Int) = (79466328471033230252061370742461828005767848057870473033555157895543925970009603226540784937616756141 : Int) * 3 * 79191280390408998432770539258511772084173571322608925698278265224014117641587710579958916023467578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH2)) = N3.frac (79466328471033230252061370742461828005767848057870473033555157895543925970009603226540784937616756141) (237573841171226995298311617775535316252520713967826777094834795672042352924763131739876748070402734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237573841171226995298311617775535316252520713967826777094834795672042352924763131739876748070402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (237573841171226995298311617775535316252520713967826777094834795672042352924763131739876748070402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79466328471033230252061370742461828005767848057870473033555157895543925970009603226540784937616756141 : Int) * 237573841171226995298311617775535316252520713967826777094834795672042352924763131739876748070402734375 = (79466328471033230252061370742461828005767848057870473033555157895543925970009603226540784937616756141 : Int) * 237573841171226995298311617775535316252520713967826777094834795672042352924763131739876748070402734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH2)) = q11EdgeS002G024082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P05LogY ^ 2) 1 4 q11EdgeS002G024082P05LogH2 q11EdgeS002G024082P05LogH1 q11EdgeS002G024082P05LogH2_exact hBridge32
theorem q11EdgeS002G024082P05LogH0_exact : hsum (q11EdgeS002G024082P05LogY ^ 2) 0 6 = q11EdgeS002G024082P05LogH0 := by
  have hBridge1 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt2 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge6 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge8 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P05LogH0 = N3.frac (449325082942322648922030540330797829821625987696352289640282509020883206688899780360578138006992513940371058460234818489787868) (448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P05LogH1 = N3.frac (79466328471033230252061370742461828005767848057870473033555157895543925970009603226540784937616756141) (237573841171226995298311617775535316252520713967826777094834795672042352924763131739876748070402734375) := rfl
  have hInt19 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (237573841171226995298311617775535316252520713967826777094834795672042352924763131739876748070402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32646302370924063235569 : Int) * (79466328471033230252061370742461828005767848057870473033555157895543925970009603226540784937616756141 : Int) * (448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125 : Int) = (864760595857507511244119578831439279646489273441646979139666334266105141581938018632130051675365795994145157889787503459743 : Int) * 5663001281650940392906225 * 237573841171226995298311617775535316252520713967826777094834795672042352924763131739876748070402734375 := rfl
  have hBridge23 : ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH1) = N3.frac (864760595857507511244119578831439279646489273441646979139666334266105141581938018632130051675365795994145157889787503459743) (448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125 + (864760595857507511244119578831439279646489273441646979139666334266105141581938018632130051675365795994145157889787503459743 : Int) * 1) * (448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125 : Int) = (449325082942322648922030540330797829821625987696352289640282509020883206688899780360578138006992513940371058460234818489787868 : Int) * 1 * 448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH1)) = N3.frac (449325082942322648922030540330797829821625987696352289640282509020883206688899780360578138006992513940371058460234818489787868) (448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (449325082942322648922030540330797829821625987696352289640282509020883206688899780360578138006992513940371058460234818489787868 : Int) * 448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125 = (449325082942322648922030540330797829821625987696352289640282509020883206688899780360578138006992513940371058460234818489787868 : Int) * 448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P05LogY ^ 2) * q11EdgeS002G024082P05LogH1)) = q11EdgeS002G024082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P05LogY ^ 2) 0 5 q11EdgeS002G024082P05LogH1 q11EdgeS002G024082P05LogH0 q11EdgeS002G024082P05LogH1_exact hBridge32
theorem q11EdgeS002G024082P05LogP0_exact : (q11EdgeS002G024082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P05LogP0 := by
  have hBridge1 : q11EdgeS002G024082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082P05LogP1_exact : (q11EdgeS002G024082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P05LogP1 := by
  have hBridge1 : q11EdgeS002G024082P05LogP1 = N3.frac (32646302370924063235569) (5663001281650940392906225) := rfl
  have hBridge2 : q11EdgeS002G024082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt4 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge8 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge10 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32646302370924063235569 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 1 * 5663001281650940392906225 := rfl
  have hBridge15 : (q11EdgeS002G024082P05LogP0 * (q11EdgeS002G024082P05LogY ^ 2)) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32646302370924063235569 : Int) * 5663001281650940392906225 = (32646302370924063235569 : Int) * 5663001281650940392906225 := rfl
  have hBridge19 : (q11EdgeS002G024082P05LogP0 * (q11EdgeS002G024082P05LogY ^ 2)) = q11EdgeS002G024082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P05LogY ^ 2) 0 q11EdgeS002G024082P05LogP0 q11EdgeS002G024082P05LogP1 q11EdgeS002G024082P05LogP0_exact hBridge19
theorem q11EdgeS002G024082P05LogP2_exact : (q11EdgeS002G024082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P05LogP2 := by
  have hBridge1 : q11EdgeS002G024082P05LogP2 = N3.frac (1065781058493802112495626118860390249186753761) (32069583515980193519188914370865360578301643750625) := rfl
  have hBridge2 : q11EdgeS002G024082P05LogP1 = N3.frac (32646302370924063235569) (5663001281650940392906225) := rfl
  have hBridge3 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt4 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge8 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge10 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge9.trans hBridge8
  have hInt11 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32069583515980193519188914370865360578301643750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32646302370924063235569 : Int) * (32646302370924063235569 : Int) * (32069583515980193519188914370865360578301643750625 : Int) = (1065781058493802112495626118860390249186753761 : Int) * 5663001281650940392906225 * 5663001281650940392906225 := rfl
  have hBridge15 : (q11EdgeS002G024082P05LogP1 * (q11EdgeS002G024082P05LogY ^ 2)) = N3.frac (1065781058493802112495626118860390249186753761) (32069583515980193519188914370865360578301643750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32069583515980193519188914370865360578301643750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32069583515980193519188914370865360578301643750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1065781058493802112495626118860390249186753761 : Int) * 32069583515980193519188914370865360578301643750625 = (1065781058493802112495626118860390249186753761 : Int) * 32069583515980193519188914370865360578301643750625 := rfl
  have hBridge19 : (q11EdgeS002G024082P05LogP1 * (q11EdgeS002G024082P05LogY ^ 2)) = q11EdgeS002G024082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P05LogY ^ 2) 1 q11EdgeS002G024082P05LogP1 q11EdgeS002G024082P05LogP2 q11EdgeS002G024082P05LogP1_exact hBridge19
theorem q11EdgeS002G024082P05LogP3_exact : (q11EdgeS002G024082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P05LogP3 := by
  have hBridge1 : q11EdgeS002G024082P05LogP3 = N3.frac (34793810696792169628796902008591375487905047868998243421325339725009) (181610092553007707164025863918595688348001614483993499617972594852910140625) := rfl
  have hBridge2 : q11EdgeS002G024082P05LogP2 = N3.frac (1065781058493802112495626118860390249186753761) (32069583515980193519188914370865360578301643750625) := rfl
  have hBridge3 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt4 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge8 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge10 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge9.trans hBridge8
  have hInt11 : (32069583515980193519188914370865360578301643750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181610092553007707164025863918595688348001614483993499617972594852910140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1065781058493802112495626118860390249186753761 : Int) * (32646302370924063235569 : Int) * (181610092553007707164025863918595688348001614483993499617972594852910140625 : Int) = (34793810696792169628796902008591375487905047868998243421325339725009 : Int) * 32069583515980193519188914370865360578301643750625 * 5663001281650940392906225 := rfl
  have hBridge15 : (q11EdgeS002G024082P05LogP2 * (q11EdgeS002G024082P05LogY ^ 2)) = N3.frac (34793810696792169628796902008591375487905047868998243421325339725009) (181610092553007707164025863918595688348001614483993499617972594852910140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181610092553007707164025863918595688348001614483993499617972594852910140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181610092553007707164025863918595688348001614483993499617972594852910140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34793810696792169628796902008591375487905047868998243421325339725009 : Int) * 181610092553007707164025863918595688348001614483993499617972594852910140625 = (34793810696792169628796902008591375487905047868998243421325339725009 : Int) * 181610092553007707164025863918595688348001614483993499617972594852910140625 := rfl
  have hBridge19 : (q11EdgeS002G024082P05LogP2 * (q11EdgeS002G024082P05LogY ^ 2)) = q11EdgeS002G024082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P05LogY ^ 2) 2 q11EdgeS002G024082P05LogP2 q11EdgeS002G024082P05LogP3 q11EdgeS002G024082P05LogP2_exact hBridge19
theorem q11EdgeS002G024082P05LogP4_exact : (q11EdgeS002G024082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P05LogP4 := by
  have hBridge1 : q11EdgeS002G024082P05LogP4 = N3.frac (1135889264644169240040287376968063940899176852049982538290724692068303826891829945247645121) (1028458186888428551074942068292360676417838588605310723354263184727456073267372864674791117187890625) := rfl
  have hBridge2 : q11EdgeS002G024082P05LogP3 = N3.frac (34793810696792169628796902008591375487905047868998243421325339725009) (181610092553007707164025863918595688348001614483993499617972594852910140625) := rfl
  have hBridge3 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt4 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge8 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge10 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge9.trans hBridge8
  have hInt11 : (181610092553007707164025863918595688348001614483993499617972594852910140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1028458186888428551074942068292360676417838588605310723354263184727456073267372864674791117187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34793810696792169628796902008591375487905047868998243421325339725009 : Int) * (32646302370924063235569 : Int) * (1028458186888428551074942068292360676417838588605310723354263184727456073267372864674791117187890625 : Int) = (1135889264644169240040287376968063940899176852049982538290724692068303826891829945247645121 : Int) * 181610092553007707164025863918595688348001614483993499617972594852910140625 * 5663001281650940392906225 := rfl
  have hBridge15 : (q11EdgeS002G024082P05LogP3 * (q11EdgeS002G024082P05LogY ^ 2)) = N3.frac (1135889264644169240040287376968063940899176852049982538290724692068303826891829945247645121) (1028458186888428551074942068292360676417838588605310723354263184727456073267372864674791117187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1028458186888428551074942068292360676417838588605310723354263184727456073267372864674791117187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1028458186888428551074942068292360676417838588605310723354263184727456073267372864674791117187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1135889264644169240040287376968063940899176852049982538290724692068303826891829945247645121 : Int) * 1028458186888428551074942068292360676417838588605310723354263184727456073267372864674791117187890625 = (1135889264644169240040287376968063940899176852049982538290724692068303826891829945247645121 : Int) * 1028458186888428551074942068292360676417838588605310723354263184727456073267372864674791117187890625 := rfl
  have hBridge19 : (q11EdgeS002G024082P05LogP3 * (q11EdgeS002G024082P05LogY ^ 2)) = q11EdgeS002G024082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P05LogY ^ 2) 3 q11EdgeS002G024082P05LogP3 q11EdgeS002G024082P05LogP4 q11EdgeS002G024082P05LogP3_exact hBridge19
theorem q11EdgeS002G024082P05LogP5_exact : (q11EdgeS002G024082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P05LogP5 := by
  have hBridge1 : q11EdgeS002G024082P05LogP5 = N3.frac (37082584393460132976943515833615241029562034370537454851373156138529865919473255700202576402398099835489136508849) (5824160030473573265075148321454108968077655823674164190404452502423598721393738212233065038380742183693206666264221181640625) := rfl
  have hBridge2 : q11EdgeS002G024082P05LogP4 = N3.frac (1135889264644169240040287376968063940899176852049982538290724692068303826891829945247645121) (1028458186888428551074942068292360676417838588605310723354263184727456073267372864674791117187890625) := rfl
  have hBridge3 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt4 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge8 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge10 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge9.trans hBridge8
  have hInt11 : (1028458186888428551074942068292360676417838588605310723354263184727456073267372864674791117187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5824160030473573265075148321454108968077655823674164190404452502423598721393738212233065038380742183693206666264221181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1135889264644169240040287376968063940899176852049982538290724692068303826891829945247645121 : Int) * (32646302370924063235569 : Int) * (5824160030473573265075148321454108968077655823674164190404452502423598721393738212233065038380742183693206666264221181640625 : Int) = (37082584393460132976943515833615241029562034370537454851373156138529865919473255700202576402398099835489136508849 : Int) * 1028458186888428551074942068292360676417838588605310723354263184727456073267372864674791117187890625 * 5663001281650940392906225 := rfl
  have hBridge15 : (q11EdgeS002G024082P05LogP4 * (q11EdgeS002G024082P05LogY ^ 2)) = N3.frac (37082584393460132976943515833615241029562034370537454851373156138529865919473255700202576402398099835489136508849) (5824160030473573265075148321454108968077655823674164190404452502423598721393738212233065038380742183693206666264221181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5824160030473573265075148321454108968077655823674164190404452502423598721393738212233065038380742183693206666264221181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5824160030473573265075148321454108968077655823674164190404452502423598721393738212233065038380742183693206666264221181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37082584393460132976943515833615241029562034370537454851373156138529865919473255700202576402398099835489136508849 : Int) * 5824160030473573265075148321454108968077655823674164190404452502423598721393738212233065038380742183693206666264221181640625 = (37082584393460132976943515833615241029562034370537454851373156138529865919473255700202576402398099835489136508849 : Int) * 5824160030473573265075148321454108968077655823674164190404452502423598721393738212233065038380742183693206666264221181640625 := rfl
  have hBridge19 : (q11EdgeS002G024082P05LogP4 * (q11EdgeS002G024082P05LogY ^ 2)) = q11EdgeS002G024082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P05LogY ^ 2) 4 q11EdgeS002G024082P05LogP4 q11EdgeS002G024082P05LogP5 q11EdgeS002G024082P05LogP4_exact hBridge19
theorem q11EdgeS002G024082P05LogP6_exact : (q11EdgeS002G024082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P05LogP6 := by
  have hBridge1 : q11EdgeS002G024082P05LogP6 = N3.frac (1210609262804209204623587530157169190208877364613307266747592291775129744746643318605627579352206825741975523182890212768246931740050081) (32982225717112025455353116656084269758905559026244836604764459396511851557804974872018061672417868114811331388762804076590614579327770480957275390625) := rfl
  have hBridge2 : q11EdgeS002G024082P05LogP5 = N3.frac (37082584393460132976943515833615241029562034370537454851373156138529865919473255700202576402398099835489136508849) (5824160030473573265075148321454108968077655823674164190404452502423598721393738212233065038380742183693206666264221181640625) := rfl
  have hBridge3 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hInt4 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge8 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge10 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge9.trans hBridge8
  have hInt11 : (5824160030473573265075148321454108968077655823674164190404452502423598721393738212233065038380742183693206666264221181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32982225717112025455353116656084269758905559026244836604764459396511851557804974872018061672417868114811331388762804076590614579327770480957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37082584393460132976943515833615241029562034370537454851373156138529865919473255700202576402398099835489136508849 : Int) * (32646302370924063235569 : Int) * (32982225717112025455353116656084269758905559026244836604764459396511851557804974872018061672417868114811331388762804076590614579327770480957275390625 : Int) = (1210609262804209204623587530157169190208877364613307266747592291775129744746643318605627579352206825741975523182890212768246931740050081 : Int) * 5824160030473573265075148321454108968077655823674164190404452502423598721393738212233065038380742183693206666264221181640625 * 5663001281650940392906225 := rfl
  have hBridge15 : (q11EdgeS002G024082P05LogP5 * (q11EdgeS002G024082P05LogY ^ 2)) = N3.frac (1210609262804209204623587530157169190208877364613307266747592291775129744746643318605627579352206825741975523182890212768246931740050081) (32982225717112025455353116656084269758905559026244836604764459396511851557804974872018061672417868114811331388762804076590614579327770480957275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32982225717112025455353116656084269758905559026244836604764459396511851557804974872018061672417868114811331388762804076590614579327770480957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32982225717112025455353116656084269758905559026244836604764459396511851557804974872018061672417868114811331388762804076590614579327770480957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1210609262804209204623587530157169190208877364613307266747592291775129744746643318605627579352206825741975523182890212768246931740050081 : Int) * 32982225717112025455353116656084269758905559026244836604764459396511851557804974872018061672417868114811331388762804076590614579327770480957275390625 = (1210609262804209204623587530157169190208877364613307266747592291775129744746643318605627579352206825741975523182890212768246931740050081 : Int) * 32982225717112025455353116656084269758905559026244836604764459396511851557804974872018061672417868114811331388762804076590614579327770480957275390625 := rfl
  have hBridge19 : (q11EdgeS002G024082P05LogP5 * (q11EdgeS002G024082P05LogY ^ 2)) = q11EdgeS002G024082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P05LogY ^ 2) 5 q11EdgeS002G024082P05LogP5 q11EdgeS002G024082P05LogP6 q11EdgeS002G024082P05LogP5_exact hBridge19
def q11EdgeS002G024082P05LogPositive : QI := ⟨((929409590181 : Rat) / 1099511627776), ((929409590183 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082P05LogPositive_exact : logPos q11EdgeS002G024082P05LogArgument q11EdgeS002G024082P05LogK = q11EdgeS002G024082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082P05LogArgument q11EdgeS002G024082P05LogK q11EdgeS002G024082P05LogDown q11EdgeS002G024082P05LogUp q11EdgeS002G024082P05LogY q11EdgeS002G024082P05LogH0 q11EdgeS002G024082P05LogP6 q11EdgeS002G024082P05LogPositive
    q11EdgeS002G024082P05LogDown_exact q11EdgeS002G024082P05LogUp_exact q11EdgeS002G024082P05LogY_exact q11EdgeS002G024082P05LogH0_exact q11EdgeS002G024082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P05LogDown = N3.frac (1280194505689) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082P05LogUp = N3.frac (640097252845) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G024082P05LogY = N3.frac (180682877913) (2379706133465) := rfl
  have hBridge7 : q11EdgeS002G024082P05LogH0 = N3.frac (449325082942322648922030540330797829821625987696352289640282509020883206688899780360578138006992513940371058460234818489787868) (448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125) := rfl
  have hBridge8 : q11EdgeS002G024082P05LogP6 = N3.frac (1210609262804209204623587530157169190208877364613307266747592291775129744746643318605627579352206825741975523182890212768246931740050081) (32982225717112025455353116656084269758905559026244836604764459396511851557804974872018061672417868114811331388762804076590614579327770480957275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1280194505689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280194505688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2379706133465 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2379706133464 rfl
  have hInt15 : (0 : Int) * 2379706133465 ≤ (180682877913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180682877913 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G024082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180682877913 : Int) * (449325082942322648922030540330797829821625987696352289640282509020883206688899780360578138006992513940371058460234818489787868 : Int) * (1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125 : Int) = (81185349104516281995834005174646966919546198902088060864513179264249561601602423987182854827614293536593014517689193474502056391112559484 : Int) * 2379706133465 * 448460322346465141410786420751966390541979498422910642661142842686617101547317842341946007955317148144376913302345030986328125 := rfl
  have hBridge21 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogH0) = N3.frac (81185349104516281995834005174646966919546198902088060864513179264249561601602423987182854827614293536593014517689193474502056391112559484) (1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (81185349104516281995834005174646966919546198902088060864513179264249561601602423987182854827614293536593014517689193474502056391112559484 : Int) * (1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125 : Int) = (162370698209032563991668010349293933839092397804176121729026358528499123203204847974365709655228587073186029035378386949004112782225118968 : Int) * 1 * 1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogH0)) = N3.frac (162370698209032563991668010349293933839092397804176121729026358528499123203204847974365709655228587073186029035378386949004112782225118968) (1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32982225717112025455353116656084269758905559026244836604764459396511851557804974872018061672417868114811331388762804076590614579327770480957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (78488004834338544982613021223887387755173175620439430575144730067524205578672113695231584764113436369275982117121521239114791140280146210137801231685416259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180682877913 : Int) * (1210609262804209204623587530157169190208877364613307266747592291775129744746643318605627579352206825741975523182890212768246931740050081 : Int) * (78488004834338544982613021223887387755173175620439430575144730067524205578672113695231584764113436369275982117121521239114791140280146210137801231685416259765625 : Int) = (218736365631599863741514500831457006496195663839215383332910942641505641719792607852177769314840505522662629094688453484087754130624313437828760953 : Int) * 2379706133465 * 32982225717112025455353116656084269758905559026244836604764459396511851557804974872018061672417868114811331388762804076590614579327770480957275390625 := rfl
  have hBridge31 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogP6) = N3.frac (218736365631599863741514500831457006496195663839215383332910942641505641719792607852177769314840505522662629094688453484087754130624313437828760953) (78488004834338544982613021223887387755173175620439430575144730067524205578672113695231584764113436369275982117121521239114791140280146210137801231685416259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2379706133465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (180682877913 : Int) * (180682877913 : Int) * (5663001281650940392906225 : Int) = (32646302370924063235569 : Int) * 2379706133465 * 2379706133465 := rfl
  have hBridge36 : (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) = N3.frac (32646302370924063235569) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G024082P05LogY ^ 2) = (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogY) := pow_two q11EdgeS002G024082P05LogY
  have hBridge38 : (q11EdgeS002G024082P05LogY ^ 2) = N3.frac (32646302370924063235569) (5663001281650940392906225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5663001281650940392906225 - (32646302370924063235569 : Int) * 1) * (5663001281650940392906225 : Int) = (5630354979280016329670656 : Int) * 1 * 5663001281650940392906225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G024082P05LogY ^ 2)) = N3.frac (5630354979280016329670656) (5663001281650940392906225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (78488004834338544982613021223887387755173175620439430575144730067524205578672113695231584764113436369275982117121521239114791140280146210137801231685416259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5663001281650940392906225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (78035533960525611050880366348743004309851194297339109231124885153412760491694261777252595864430437769018165958661622995172803532783093944663157401190400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5630354979280016329670656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (218736365631599863741514500831457006496195663839215383332910942641505641719792607852177769314840505522662629094688453484087754130624313437828760953 : Int) * 5663001281650940392906225 * (78035533960525611050880366348743004309851194297339109231124885153412760491694261777252595864430437769018165958661622995172803532783093944663157401190400000000000 : Int) = (218736365631599863741514500831457006496195663839215383332910942641505641719792607852177769314840505522662629094688453484087754130624313437828760953 : Int) * 78488004834338544982613021223887387755173175620439430575144730067524205578672113695231584764113436369275982117121521239114791140280146210137801231685416259765625 * (5630354979280016329670656 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogP6) / ((1 : Rat) - (q11EdgeS002G024082P05LogY ^ 2))) = N3.frac (218736365631599863741514500831457006496195663839215383332910942641505641719792607852177769314840505522662629094688453484087754130624313437828760953) (78035533960525611050880366348743004309851194297339109231124885153412760491694261777252595864430437769018165958661622995172803532783093944663157401190400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78035533960525611050880366348743004309851194297339109231124885153412760491694261777252595864430437769018165958661622995172803532783093944663157401190400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39017766980262805525440183174371502154925597148669554615562442576706380245847130888626297932215218884509082979330811497586401766391546972331578700595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (218736365631599863741514500831457006496195663839215383332910942641505641719792607852177769314840505522662629094688453484087754130624313437828760953 : Int) * (39017766980262805525440183174371502154925597148669554615562442576706380245847130888626297932215218884509082979330811497586401766391546972331578700595200000000000 : Int) = (218736365631599863741514500831457006496195663839215383332910942641505641719792607852177769314840505522662629094688453484087754130624313437828760953 : Int) * 1 * 78035533960525611050880366348743004309851194297339109231124885153412760491694261777252595864430437769018165958661622995172803532783093944663157401190400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogP6) / ((1 : Rat) - (q11EdgeS002G024082P05LogY ^ 2)))) = N3.frac (218736365631599863741514500831457006496195663839215383332910942641505641719792607852177769314840505522662629094688453484087754130624313437828760953) (39017766980262805525440183174371502154925597148669554615562442576706380245847130888626297932215218884509082979330811497586401766391546972331578700595200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G024082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G024082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G024082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G024082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((640097252845 : Int) * 1099511627776 - (1280194505689 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G024082P05LogUp - q11EdgeS002G024082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1280194505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1280194505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1280194505689 : Int) = (1 : Int) * 1099511627776 * (1280194505689 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G024082P05LogUp - q11EdgeS002G024082P05LogDown) / q11EdgeS002G024082P05LogDown) = N3.frac (1) (1280194505689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39017766980262805525440183174371502154925597148669554615562442576706380245847130888626297932215218884509082979330811497586401766391546972331578700595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (273124368861839638678081282220600515084479180040686882308937098036944661720929916220384085525506532191563580855315680483104812364740828806321050904166400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((162370698209032563991668010349293933839092397804176121729026358528499123203204847974365709655228587073186029035378386949004112782225118968 : Int) * 39017766980262805525440183174371502154925597148669554615562442576706380245847130888626297932215218884509082979330811497586401766391546972331578700595200000000000 - (218736365631599863741514500831457006496195663839215383332910942641505641719792607852177769314840505522662629094688453484087754130624313437828760953 : Int) * 1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125) * (273124368861839638678081282220600515084479180040686882308937098036944661720929916220384085525506532191563580855315680483104812364740828806321050904166400000000000 : Int) = (41554757688652983681903267563392538289701900849236312829792082591450796281491914570225110918105860721745758387152643979052820909145207323230090093400644192246193 : Int) * 1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125 * 39017766980262805525440183174371502154925597148669554615562442576706380245847130888626297932215218884509082979330811497586401766391546972331578700595200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogP6) / ((1 : Rat) - (q11EdgeS002G024082P05LogY ^ 2))))) = N3.frac (41554757688652983681903267563392538289701900849236312829792082591450796281491914570225110918105860721745758387152643979052820909145207323230090093400644192246193) (273124368861839638678081282220600515084479180040686882308937098036944661720929916220384085525506532191563580855315680483104812364740828806321050904166400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G024082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (273124368861839638678081282220600515084479180040686882308937098036944661720929916220384085525506532191563580855315680483104812364740828806321050904166400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2667230164666402721465637521685551905121866992584832835048213848017037712118456213089688335210024728433238094290192192217820433249422156311729012736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((41554757688652983681903267563392538289701900849236312829792082591450796281491914570225110918105860721745758387152643979052820909145207323230090093400644192246193 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 273124368861839638678081282220600515084479180040686882308937098036944661720929916220384085525506532191563580855315680483104812364740828806321050904166400000000000) * (2667230164666402721465637521685551905121866992584832835048213848017037712118456213089688335210024728433238094290192192217820433249422156311729012736000000000000000000000 : Int) = (2254591249096207500737303444812691676327601196617958798119146365789388389786088621881377890234222514785836137318129260886290971303891371500105698722934591962619682250537 : Int) * 273124368861839638678081282220600515084479180040686882308937098036944661720929916220384085525506532191563580855315680483104812364740828806321050904166400000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogP6) / ((1 : Rat) - (q11EdgeS002G024082P05LogY ^ 2))))) + ((q11EdgeS002G024082P05LogK : Rat) * L2.lo)) = N3.frac (2254591249096207500737303444812691676327601196617958798119146365789388389786088621881377890234222514785836137318129260886290971303891371500105698722934591962619682250537) (2667230164666402721465637521685551905121866992584832835048213848017037712118456213089688335210024728433238094290192192217820433249422156311729012736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39017766980262805525440183174371502154925597148669554615562442576706380245847130888626297932215218884509082979330811497586401766391546972331578700595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4965897615669811612328750585829100274263257818921579678344310873398993849471453022188801555009209676210246924642103281510996588449833251024019107348480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((162370698209032563991668010349293933839092397804176121729026358528499123203204847974365709655228587073186029035378386949004112782225118968 : Int) * 39017766980262805525440183174371502154925597148669554615562442576706380245847130888626297932215218884509082979330811497586401766391546972331578700595200000000000 + (218736365631599863741514500831457006496195663839215383332910942641505641719792607852177769314840505522662629094688453484087754130624313437828760953 : Int) * 1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125) * (4965897615669811612328750585829100274263257818921579678344310873398993849471453022188801555009209676210246924642103281510996588449833251024019107348480000000000 : Int) = (755541048884655381654947453845180354412973477224131992165196938305771946085252648167439782083923476554839384622362931924729937227163355487053069705250432634537 : Int) * 1067203779703574097777067008572588577032286177959284750818346512367828335424113011340958794975139901098465783936335018205830517621533203125 * 39017766980262805525440183174371502154925597148669554615562442576706380245847130888626297932215218884509082979330811497586401766391546972331578700595200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogP6) / ((1 : Rat) - (q11EdgeS002G024082P05LogY ^ 2))))) = N3.frac (755541048884655381654947453845180354412973477224131992165196938305771946085252648167439782083923476554839384622362931924729937227163355487053069705250432634537) (4965897615669811612328750585829100274263257818921579678344310873398993849471453022188801555009209676210246924642103281510996588449833251024019107348480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4965897615669811612328750585829100274263257818921579678344310873398993849471453022188801555009209676210246924642103281510996588449833251024019107348480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1280194505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (54624873772367927735616256444120103016895836008137376461787419607388932344185983244076817105101306438312716171063136096620962472948165761264210180833280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((755541048884655381654947453845180354412973477224131992165196938305771946085252648167439782083923476554839384622362931924729937227163355487053069705250432634537 : Int) * 1280194505689 + (1 : Int) * 4965897615669811612328750585829100274263257818921579678344310873398993849471453022188801555009209676210246924642103281510996588449833251024019107348480000000000) * (54624873772367927735616256444120103016895836008137376461787419607388932344185983244076817105101306438312716171063136096620962472948165761264210180833280000000000 : Int) = (8310951537773878396931352045642870935988478206286786915374791004644399578643174164355884985483902924037911758922723224428468568721311939719184807633274758979907 : Int) * 4965897615669811612328750585829100274263257818921579678344310873398993849471453022188801555009209676210246924642103281510996588449833251024019107348480000000000 * 1280194505689 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogP6) / ((1 : Rat) - (q11EdgeS002G024082P05LogY ^ 2))))) + ((q11EdgeS002G024082P05LogUp - q11EdgeS002G024082P05LogDown) / q11EdgeS002G024082P05LogDown)) = N3.frac (8310951537773878396931352045642870935988478206286786915374791004644399578643174164355884985483902924037911758922723224428468568721311939719184807633274758979907) (54624873772367927735616256444120103016895836008137376461787419607388932344185983244076817105101306438312716171063136096620962472948165761264210180833280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G024082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (54624873772367927735616256444120103016895836008137376461787419607388932344185983244076817105101306438312716171063136096620962472948165761264210180833280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2667230164666402721465637521685551905121866992584832835048213848017037712118456213089688335210024728433238094290192192217820433249422156311729012736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((8310951537773878396931352045642870935988478206286786915374791004644399578643174164355884985483902924037911758922723224428468568721311939719184807633274758979907 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 54624873772367927735616256444120103016895836008137376461787419607388932344185983244076817105101306438312716171063136096620962472948165761264210180833280000000000) * (2667230164666402721465637521685551905121866992584832835048213848017037712118456213089688335210024728433238094290192192217820433249422156311729012736000000000000000000000 : Int) = (2254591249098320863071547751782258629735009121075167999898114643248488863360628595998480025693544622350916064007450341699582822039405707983005491273036842269842954232023 : Int) * 54624873772367927735616256444120103016895836008137376461787419607388932344185983244076817105101306438312716171063136096620962472948165761264210180833280000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogP6) / ((1 : Rat) - (q11EdgeS002G024082P05LogY ^ 2))))) + ((q11EdgeS002G024082P05LogUp - q11EdgeS002G024082P05LogDown) / q11EdgeS002G024082P05LogDown)) + ((q11EdgeS002G024082P05LogK : Rat) * L2.hi)) = N3.frac (2254591249098320863071547751782258629735009121075167999898114643248488863360628595998480025693544622350916064007450341699582822039405707983005491273036842269842954232023) (2667230164666402721465637521685551905121866992584832835048213848017037712118456213089688335210024728433238094290192192217820433249422156311729012736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2667230164666402721465637521685551905121866992584832835048213848017037712118456213089688335210024728433238094290192192217820433249422156311729012736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (929409590181 : Int) * 2667230164666402721465637521685551905121866992584832835048213848017037712118456213089688335210024728433238094290192192217820433249422156311729012736000000000000000000000 ≤ (2254591249096207500737303444812691676327601196617958798119146365789388389786088621881377890234222514785836137318129260886290971303891371500105698722934591962619682250537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2293698027051970067189511974848721090916853015930381979121108115541626750905932248641415717951283938815601335371087950120394588416967548414168087182333376503831920115712 rfl
  have hInt114 : (2254591249096207500737303444812691676327601196617958798119146365789388389786088621881377890234222514785836137318129260886290971303891371500105698722934591962619682250537 : Int) * 1099511627776 < ((929409590181 : Int)+1) * 2667230164666402721465637521685551905121866992584832835048213848017037712118456213089688335210024728433238094290192192217820433249422156311729012736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373532137614432654276125546836830814205013976654450855927105732475410961212523964448272617258740789617636758919104242097425844832454607897560925553666623496168079884287 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogP6) / ((1 : Rat) - (q11EdgeS002G024082P05LogY ^ 2))))) + ((q11EdgeS002G024082P05LogK : Rat) * L2.lo))) = N3.frac (929409590181) 1099511627776 := root129_rdn_cert (929409590181 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2667230164666402721465637521685551905121866992584832835048213848017037712118456213089688335210024728433238094290192192217820433249422156311729012736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((929409590183 : Int)-1) * 2667230164666402721465637521685551905121866992584832835048213848017037712118456213089688335210024728433238094290192192217820433249422156311729012736000000000000000000000 < (2254591249098320863071547751782258629735009121075167999898114643248488863360628595998480025693544622350916064007450341699582822039405707983005491273036842269842954232023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1950134322591012288693457087959405902582716729504594854995265232199509250663353434476627305125253260100531442415060497063565114065279087558082344981989243536276715470847 rfl
  have hInt118 : (2254591249098320863071547751782258629735009121075167999898114643248488863360628595998480025693544622350916064007450341699582822039405707983005491273036842269842954232023 : Int) * 1099511627776 ≤ (929409590183 : Int) * 2667230164666402721465637521685551905121866992584832835048213848017037712118456213089688335210024728433238094290192192217820433249422156311729012736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 717095842075390432772180433726146002539150263080237980052948615817528461455102778613061030084771468332706651875131695154255319184143068753646667754010756463723284529152 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogP6) / ((1 : Rat) - (q11EdgeS002G024082P05LogY ^ 2))))) + ((q11EdgeS002G024082P05LogUp - q11EdgeS002G024082P05LogDown) / q11EdgeS002G024082P05LogDown)) + ((q11EdgeS002G024082P05LogK : Rat) * L2.hi))) = N3.frac (929409590183) 1099511627776 := root129_rup_cert (929409590183 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G024082P05LogPositive.lo = N3.frac (929409590181) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G024082P05LogPositive.hi = N3.frac (929409590183) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (929409590181 : Int) * 1099511627776 = (929409590181 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogP6) / ((1 : Rat) - (q11EdgeS002G024082P05LogY ^ 2))))) + ((q11EdgeS002G024082P05LogK : Rat) * L2.lo))) = q11EdgeS002G024082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (929409590183 : Int) * 1099511627776 = (929409590183 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P05LogY * q11EdgeS002G024082P05LogP6) / ((1 : Rat) - (q11EdgeS002G024082P05LogY ^ 2))))) + ((q11EdgeS002G024082P05LogUp - q11EdgeS002G024082P05LogDown) / q11EdgeS002G024082P05LogDown)) + ((q11EdgeS002G024082P05LogK : Rat) * L2.hi))) = q11EdgeS002G024082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G024082P05LogValue : QI := ⟨((929409590181 : Rat) / 1099511627776), ((929409590183 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082P05LogValue_exact : logI q11EdgeS002G024082P05LogArgument = q11EdgeS002G024082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082P05LogArgument q11EdgeS002G024082P05LogK q11EdgeS002G024082P05LogPositive q11EdgeS002G024082P05LogValue q11EdgeS002G024082P05LogK_exact q11EdgeS002G024082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P05LogArgument = N3.frac (1474253047201700759433399469022026562569) (633090659457809381620007139840006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (633090659457809381620007139840006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633090659457809381620007139840006249999 rfl
  have hInt7 : (0 : Int) * 633090659457809381620007139840006250000 < (1474253047201700759433399469022026562569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1474253047201700759433399469022026562568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P05LogPositive.lo = N3.frac (929409590181) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G024082P05LogPositive.hi = N3.frac (929409590183) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G024082P05LogValue.lo = N3.frac (929409590181) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G024082P05LogValue.hi = N3.frac (929409590183) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (929409590181 : Int) * 1099511627776 = (929409590181 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G024082P05LogPositive.lo = q11EdgeS002G024082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (929409590183 : Int) * 1099511627776 = (929409590183 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G024082P05LogPositive.hi = q11EdgeS002G024082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082P05AtanMagnitude : Rat := ((38119642538106492413 : Rat) / 4598467132500000000)
def q11EdgeS002G024082P05AtanReduced : Rat := ((4598467132500000000 : Rat) / 38119642538106492413)
def q11EdgeS002G024082P05AtanRatio : Rat := ((4598467132500000000 : Rat) / 38119642538106492413)
def q11EdgeS002G024082P05AtanDown : Rat := ((132636817805 : Rat) / 1099511627776)
def q11EdgeS002G024082P05AtanUp : Rat := ((66318408903 : Rat) / 549755813888)
def q11EdgeS002G024082P05AtanIndex : Nat := 0
theorem q11EdgeS002G024082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082P05AtanArgument = q11EdgeS002G024082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082P05AtanArgument = N3.frac (38119642538106492413) (4598467132500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4598467132500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4598467132499999999 rfl
  have hInt5 : (0 : Int) * 4598467132500000000 ≤ (38119642538106492413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38119642538106492413 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082P05AtanMagnitude = N3.frac (38119642538106492413) (4598467132500000000) := rfl
  have hInt8 : (4598467132500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4598467132500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38119642538106492413 : Int) * 4598467132500000000 = (38119642538106492413 : Int) * 4598467132500000000 := rfl
  have hBridge11 : q11EdgeS002G024082P05AtanArgument = q11EdgeS002G024082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082P05AtanMagnitude = q11EdgeS002G024082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G024082P05AtanMagnitude = N3.frac (38119642538106492413) (4598467132500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4598467132500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4598467132499999999 rfl
  have hInt5 : (1 : Int) * 4598467132500000000 < (38119642538106492413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33521175405606492412 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4598467132500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38119642538106492413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38119642538106492413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4598467132500000000 * (38119642538106492413 : Int) = (4598467132500000000 : Int) * 1 * (38119642538106492413 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082P05AtanMagnitude) = N3.frac (4598467132500000000) (38119642538106492413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082P05AtanReduced = N3.frac (4598467132500000000) (38119642538106492413) := rfl
  have hInt14 : (38119642538106492413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (38119642538106492413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4598467132500000000 : Int) * 38119642538106492413 = (4598467132500000000 : Int) * 38119642538106492413 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082P05AtanMagnitude) = q11EdgeS002G024082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082P05AtanIndex_exact : atIdx q11EdgeS002G024082P05AtanReduced = q11EdgeS002G024082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G024082P05AtanReduced = N3.frac (4598467132500000000) (38119642538106492413) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (38119642538106492413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38119642538106492412 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4598467132500000000 : Int) * 8 < (1 : Int) * 38119642538106492413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1331905478106492412 rfl
  have hBridge13 : q11EdgeS002G024082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G024082P05AtanIndex]
theorem q11EdgeS002G024082P05AtanRatio_exact : (q11EdgeS002G024082P05AtanReduced - (q11EdgeS002G024082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082P05AtanReduced * ((q11EdgeS002G024082P05AtanIndex : Rat) / 4)) = q11EdgeS002G024082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G024082P05AtanReduced = N3.frac (4598467132500000000) (38119642538106492413) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G024082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G024082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G024082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (38119642538106492413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38119642538106492413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4598467132500000000 : Int) * 1 - (0 : Int) * 38119642538106492413) * (38119642538106492413 : Int) = (4598467132500000000 : Int) * 38119642538106492413 * 1 := rfl
  have hBridge16 : (q11EdgeS002G024082P05AtanReduced - ((q11EdgeS002G024082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (4598467132500000000) (38119642538106492413) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (38119642538106492413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4598467132500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 38119642538106492413 * 1 := rfl
  have hBridge22 : (q11EdgeS002G024082P05AtanReduced * ((q11EdgeS002G024082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082P05AtanReduced * ((q11EdgeS002G024082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (38119642538106492413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38119642538106492413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4598467132500000000 : Int) * 1 * (38119642538106492413 : Int) = (4598467132500000000 : Int) * 38119642538106492413 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P05AtanReduced - ((q11EdgeS002G024082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P05AtanReduced * ((q11EdgeS002G024082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4598467132500000000) (38119642538106492413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082P05AtanRatio = N3.frac (4598467132500000000) (38119642538106492413) := rfl
  have hInt35 : (38119642538106492413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (38119642538106492413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4598467132500000000 : Int) * 38119642538106492413 = (4598467132500000000 : Int) * 38119642538106492413 := rfl
  have hBridge38 : ((q11EdgeS002G024082P05AtanReduced - ((q11EdgeS002G024082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P05AtanReduced * ((q11EdgeS002G024082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082P05AtanDown_exact : rdn q11EdgeS002G024082P05AtanRatio = q11EdgeS002G024082P05AtanDown := by
  have hBridge1 : q11EdgeS002G024082P05AtanRatio = N3.frac (4598467132500000000) (38119642538106492413) := rfl
  have hInt2 : 0 < (38119642538106492413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (132636817805 : Int) * 38119642538106492413 ≤ (4598467132500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10951468449304186535 rfl
  have hInt4 : (4598467132500000000 : Int) * 1099511627776 < ((132636817805 : Int)+1) * 38119642538106492413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27168174088802305877 rfl
  have hBridge5 : (rdn q11EdgeS002G024082P05AtanRatio) = N3.frac (132636817805) 1099511627776 := root129_rdn_cert (132636817805 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132636817805 : Int) * 1099511627776 = (132636817805 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082P05AtanRatio) = q11EdgeS002G024082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082P05AtanUp_exact : rup q11EdgeS002G024082P05AtanRatio = q11EdgeS002G024082P05AtanUp := by
  have hBridge1 : q11EdgeS002G024082P05AtanRatio = N3.frac (4598467132500000000) (38119642538106492413) := rfl
  have hInt2 : 0 < (38119642538106492413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((132636817806 : Int)-1) * 38119642538106492413 < (4598467132500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10951468449304186534 rfl
  have hInt4 : (4598467132500000000 : Int) * 1099511627776 ≤ (132636817806 : Int) * 38119642538106492413 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27168174088802305878 rfl
  have hBridge5 : (rup q11EdgeS002G024082P05AtanRatio) = N3.frac (132636817806) 1099511627776 := root129_rup_cert (132636817806 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P05AtanUp = N3.frac (66318408903) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132636817806 : Int) * 549755813888 = (66318408903 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082P05AtanRatio) = q11EdgeS002G024082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082P05AtanH0 : Rat := ((1780893796834173401401520688431917687708200575057728964903492193624249974438601317860539579717507116819783493499791233926793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G024082P05AtanH1 : Rat := ((489149139539800797122092200434861376874693856428947081123108830233395322251635204210872500219509791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G024082P05AtanH2 : Rat := ((1211840157086246659933470875084366634620623584813450704816571865010486444893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G024082P05AtanH3 : Rat := ((143070519919706278116850106219389840400514191169199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G024082P05AtanH4 : Rat := ((13139851286823990036605711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G024082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P05AtanP1 : Rat := ((17592525437436765018025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G024082P05AtanP2 : Rat := ((309496951266859640348383915684820378574900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G024082P05AtanP3 : Rat := ((5444832987971355039436368075928772703068609707926851920290708765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G024082P05AtanP4 : Rat := ((95788362843480891136776867010654781067449329221200172234940951858363960980383228625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G024082P05AtanP5 : Rat := ((1685159209934360232971093050749207797015080000352528364730051488199587494124696400264978591895804557300791015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G024082P05AtanP6 : Rat := ((29646206266901074091567176187219832732200957562009586181328233502046593035798480378232907023046769717360300198995234086411211181640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G024082P05AtanH6_exact : hsum (-q11EdgeS002G024082P05AtanDown ^ 2) 6 0 = q11EdgeS002G024082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132636817805 : Int) * (132636817805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05AtanDown ^ 2) = (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) := pow_two q11EdgeS002G024082P05AtanDown
  have hBridge8 : (q11EdgeS002G024082P05AtanDown ^ 2) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P05AtanDown ^ 2)) = N3.frac (-17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082P05AtanH5_exact : hsum (-q11EdgeS002G024082P05AtanDown ^ 2) 5 1 = q11EdgeS002G024082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132636817805 : Int) * (132636817805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05AtanDown ^ 2) = (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) := pow_two q11EdgeS002G024082P05AtanDown
  have hBridge8 : (q11EdgeS002G024082P05AtanDown ^ 2) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P05AtanDown ^ 2)) = N3.frac (-17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17592525437436765018025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH6)) = q11EdgeS002G024082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P05AtanDown ^ 2) 5 0 q11EdgeS002G024082P05AtanH6 q11EdgeS002G024082P05AtanH5 q11EdgeS002G024082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_642d49674c77b3b5 : q11EdgeS002G024082P05AtanH4 = N3.frac (13139851286823990036605711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanH4_exact : hsum (-q11EdgeS002G024082P05AtanDown ^ 2) 4 2 = q11EdgeS002G024082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132636817805 : Int) * (132636817805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05AtanDown ^ 2) = (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) := pow_two q11EdgeS002G024082P05AtanDown
  have hBridge8 : (q11EdgeS002G024082P05AtanDown ^ 2) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P05AtanDown ^ 2)) = N3.frac (-17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P05AtanH4 = N3.frac (13139851286823990036605711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_642d49674c77b3b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17592525437436765018025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17592525437436765018025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH5) = N3.frac (-17592525437436765018025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17592525437436765018025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13139851286823990036605711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH5)) = N3.frac (13139851286823990036605711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13139851286823990036605711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13139851286823990036605711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH5)) = q11EdgeS002G024082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P05AtanDown ^ 2) 4 1 q11EdgeS002G024082P05AtanH5 q11EdgeS002G024082P05AtanH4 q11EdgeS002G024082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7ba1ea1e5fb0d44b : q11EdgeS002G024082P05AtanH3 = N3.frac (143070519919706278116850106219389840400514191169199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanH3_exact : hsum (-q11EdgeS002G024082P05AtanDown ^ 2) 3 3 = q11EdgeS002G024082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132636817805 : Int) * (132636817805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05AtanDown ^ 2) = (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) := pow_two q11EdgeS002G024082P05AtanDown
  have hBridge8 : (q11EdgeS002G024082P05AtanDown ^ 2) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P05AtanDown ^ 2)) = N3.frac (-17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P05AtanH3 = N3.frac (143070519919706278116850106219389840400514191169199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ba1ea1e5fb0d44b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P05AtanH4 = N3.frac (13139851286823990036605711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_642d49674c77b3b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17592525437436765018025 : Int) * (13139851286823990036605711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-231163168007587255044956031360311220774732940775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH4) = N3.frac (-231163168007587255044956031360311220774732940775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-231163168007587255044956031360311220774732940775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143070519919706278116850106219389840400514191169199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH4)) = N3.frac (143070519919706278116850106219389840400514191169199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143070519919706278116850106219389840400514191169199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143070519919706278116850106219389840400514191169199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH4)) = q11EdgeS002G024082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P05AtanDown ^ 2) 3 2 q11EdgeS002G024082P05AtanH4 q11EdgeS002G024082P05AtanH3 q11EdgeS002G024082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c109af6e1daba6f1 : q11EdgeS002G024082P05AtanH2 = N3.frac (1211840157086246659933470875084366634620623584813450704816571865010486444893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanH2_exact : hsum (-q11EdgeS002G024082P05AtanDown ^ 2) 2 4 = q11EdgeS002G024082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132636817805 : Int) * (132636817805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05AtanDown ^ 2) = (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) := pow_two q11EdgeS002G024082P05AtanDown
  have hBridge8 : (q11EdgeS002G024082P05AtanDown ^ 2) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P05AtanDown ^ 2)) = N3.frac (-17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P05AtanH2 = N3.frac (1211840157086246659933470875084366634620623584813450704816571865010486444893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c109af6e1daba6f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P05AtanH3 = N3.frac (143070519919706278116850106219389840400514191169199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ba1ea1e5fb0d44b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17592525437436765018025 : Int) * (143070519919706278116850106219389840400514191169199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2516971761034736093550858586095179369564551144270646632340246497059811975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH3) = N3.frac (-2516971761034736093550858586095179369564551144270646632340246497059811975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2516971761034736093550858586095179369564551144270646632340246497059811975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211840157086246659933470875084366634620623584813450704816571865010486444893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH3)) = N3.frac (1211840157086246659933470875084366634620623584813450704816571865010486444893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211840157086246659933470875084366634620623584813450704816571865010486444893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211840157086246659933470875084366634620623584813450704816571865010486444893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH3)) = q11EdgeS002G024082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P05AtanDown ^ 2) 2 3 q11EdgeS002G024082P05AtanH3 q11EdgeS002G024082P05AtanH2 q11EdgeS002G024082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1bc5012cf71fde95 : q11EdgeS002G024082P05AtanH1 = N3.frac (489149139539800797122092200434861376874693856428947081123108830233395322251635204210872500219509791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanH1_exact : hsum (-q11EdgeS002G024082P05AtanDown ^ 2) 1 5 = q11EdgeS002G024082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132636817805 : Int) * (132636817805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05AtanDown ^ 2) = (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) := pow_two q11EdgeS002G024082P05AtanDown
  have hBridge8 : (q11EdgeS002G024082P05AtanDown ^ 2) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P05AtanDown ^ 2)) = N3.frac (-17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P05AtanH1 = N3.frac (489149139539800797122092200434861376874693856428947081123108830233395322251635204210872500219509791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1bc5012cf71fde95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P05AtanH2 = N3.frac (1211840157086246659933470875084366634620623584813450704816571865010486444893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c109af6e1daba6f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17592525437436765018025 : Int) * (1211840157086246659933470875084366634620623584813450704816571865010486444893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-4263865757929431911157813690305161598530888235439708734657781173537434403692762844431741862839265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH2) = N3.frac (-4263865757929431911157813690305161598530888235439708734657781173537434403692762844431741862839265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-4263865757929431911157813690305161598530888235439708734657781173537434403692762844431741862839265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489149139539800797122092200434861376874693856428947081123108830233395322251635204210872500219509791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH2)) = N3.frac (489149139539800797122092200434861376874693856428947081123108830233395322251635204210872500219509791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489149139539800797122092200434861376874693856428947081123108830233395322251635204210872500219509791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489149139539800797122092200434861376874693856428947081123108830233395322251635204210872500219509791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH2)) = q11EdgeS002G024082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P05AtanDown ^ 2) 1 4 q11EdgeS002G024082P05AtanH2 q11EdgeS002G024082P05AtanH1 q11EdgeS002G024082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4e7ebf14d3dafe69 : q11EdgeS002G024082P05AtanH0 = N3.frac (1780893796834173401401520688431917687708200575057728964903492193624249974438601317860539579717507116819783493499791233926793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanH0_exact : hsum (-q11EdgeS002G024082P05AtanDown ^ 2) 0 6 = q11EdgeS002G024082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132636817805 : Int) * (132636817805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P05AtanDown ^ 2) = (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) := pow_two q11EdgeS002G024082P05AtanDown
  have hBridge8 : (q11EdgeS002G024082P05AtanDown ^ 2) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P05AtanDown ^ 2)) = N3.frac (-17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P05AtanH0 = N3.frac (1780893796834173401401520688431917687708200575057728964903492193624249974438601317860539579717507116819783493499791233926793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e7ebf14d3dafe69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P05AtanH1 = N3.frac (489149139539800797122092200434861376874693856428947081123108830233395322251635204210872500219509791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1bc5012cf71fde95
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17592525437436765018025 : Int) * (489149139539800797122092200434861376874693856428947081123108830233395322251635204210872500219509791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-8605368680054251230031297766169541202285539372922929488154740458418827619069630017804650105628400365297404677322778982775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH1) = N3.frac (-8605368680054251230031297766169541202285539372922929488154740458418827619069630017804650105628400365297404677322778982775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-8605368680054251230031297766169541202285539372922929488154740458418827619069630017804650105628400365297404677322778982775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1780893796834173401401520688431917687708200575057728964903492193624249974438601317860539579717507116819783493499791233926793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH1)) = N3.frac (1780893796834173401401520688431917687708200575057728964903492193624249974438601317860539579717507116819783493499791233926793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1780893796834173401401520688431917687708200575057728964903492193624249974438601317860539579717507116819783493499791233926793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1780893796834173401401520688431917687708200575057728964903492193624249974438601317860539579717507116819783493499791233926793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P05AtanDown ^ 2)) * q11EdgeS002G024082P05AtanH1)) = q11EdgeS002G024082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P05AtanDown ^ 2) 0 5 q11EdgeS002G024082P05AtanH1 q11EdgeS002G024082P05AtanH0 q11EdgeS002G024082P05AtanH1_exact hBridge33
theorem q11EdgeS002G024082P05AtanP0_exact : (q11EdgeS002G024082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G024082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fb316a6c67db7767 : q11EdgeS002G024082P05AtanP1 = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanP1_exact : (q11EdgeS002G024082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G024082P05AtanP1 = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb316a6c67db7767
  have hBridge2 : q11EdgeS002G024082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132636817805 : Int) * (132636817805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P05AtanDown ^ 2) = (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) := pow_two q11EdgeS002G024082P05AtanDown
  have hBridge10 : (q11EdgeS002G024082P05AtanDown ^ 2) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17592525437436765018025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P05AtanP0 * (q11EdgeS002G024082P05AtanDown ^ 2)) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17592525437436765018025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17592525437436765018025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P05AtanP0 * (q11EdgeS002G024082P05AtanDown ^ 2)) = q11EdgeS002G024082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P05AtanDown ^ 2) 0 q11EdgeS002G024082P05AtanP0 q11EdgeS002G024082P05AtanP1 q11EdgeS002G024082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9844afd71c1e43ce : q11EdgeS002G024082P05AtanP2 = N3.frac (309496951266859640348383915684820378574900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanP2_exact : (q11EdgeS002G024082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G024082P05AtanP2 = N3.frac (309496951266859640348383915684820378574900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9844afd71c1e43ce
  have hBridge2 : q11EdgeS002G024082P05AtanP1 = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb316a6c67db7767
  have hBridge3 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132636817805 : Int) * (132636817805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P05AtanDown ^ 2) = (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) := pow_two q11EdgeS002G024082P05AtanDown
  have hBridge10 : (q11EdgeS002G024082P05AtanDown ^ 2) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17592525437436765018025 : Int) * (17592525437436765018025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (309496951266859640348383915684820378574900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P05AtanP1 * (q11EdgeS002G024082P05AtanDown ^ 2)) = N3.frac (309496951266859640348383915684820378574900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (309496951266859640348383915684820378574900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (309496951266859640348383915684820378574900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P05AtanP1 * (q11EdgeS002G024082P05AtanDown ^ 2)) = q11EdgeS002G024082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P05AtanDown ^ 2) 1 q11EdgeS002G024082P05AtanP1 q11EdgeS002G024082P05AtanP2 q11EdgeS002G024082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8d425f6d369b5974 : q11EdgeS002G024082P05AtanP3 = N3.frac (5444832987971355039436368075928772703068609707926851920290708765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanP3_exact : (q11EdgeS002G024082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G024082P05AtanP3 = N3.frac (5444832987971355039436368075928772703068609707926851920290708765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d425f6d369b5974
  have hBridge2 : q11EdgeS002G024082P05AtanP2 = N3.frac (309496951266859640348383915684820378574900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9844afd71c1e43ce
  have hBridge3 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132636817805 : Int) * (132636817805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P05AtanDown ^ 2) = (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) := pow_two q11EdgeS002G024082P05AtanDown
  have hBridge10 : (q11EdgeS002G024082P05AtanDown ^ 2) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (309496951266859640348383915684820378574900625 : Int) * (17592525437436765018025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5444832987971355039436368075928772703068609707926851920290708765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P05AtanP2 * (q11EdgeS002G024082P05AtanDown ^ 2)) = N3.frac (5444832987971355039436368075928772703068609707926851920290708765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5444832987971355039436368075928772703068609707926851920290708765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5444832987971355039436368075928772703068609707926851920290708765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P05AtanP2 * (q11EdgeS002G024082P05AtanDown ^ 2)) = q11EdgeS002G024082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P05AtanDown ^ 2) 2 q11EdgeS002G024082P05AtanP2 q11EdgeS002G024082P05AtanP3 q11EdgeS002G024082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_98faa18f8b8e1bbf : q11EdgeS002G024082P05AtanP4 = N3.frac (95788362843480891136776867010654781067449329221200172234940951858363960980383228625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanP4_exact : (q11EdgeS002G024082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G024082P05AtanP4 = N3.frac (95788362843480891136776867010654781067449329221200172234940951858363960980383228625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98faa18f8b8e1bbf
  have hBridge2 : q11EdgeS002G024082P05AtanP3 = N3.frac (5444832987971355039436368075928772703068609707926851920290708765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d425f6d369b5974
  have hBridge3 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132636817805 : Int) * (132636817805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P05AtanDown ^ 2) = (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) := pow_two q11EdgeS002G024082P05AtanDown
  have hBridge10 : (q11EdgeS002G024082P05AtanDown ^ 2) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5444832987971355039436368075928772703068609707926851920290708765625 : Int) * (17592525437436765018025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (95788362843480891136776867010654781067449329221200172234940951858363960980383228625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P05AtanP3 * (q11EdgeS002G024082P05AtanDown ^ 2)) = N3.frac (95788362843480891136776867010654781067449329221200172234940951858363960980383228625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95788362843480891136776867010654781067449329221200172234940951858363960980383228625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (95788362843480891136776867010654781067449329221200172234940951858363960980383228625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P05AtanP3 * (q11EdgeS002G024082P05AtanDown ^ 2)) = q11EdgeS002G024082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P05AtanDown ^ 2) 3 q11EdgeS002G024082P05AtanP3 q11EdgeS002G024082P05AtanP4 q11EdgeS002G024082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_064497e22f59d9c7 : q11EdgeS002G024082P05AtanP5 = N3.frac (1685159209934360232971093050749207797015080000352528364730051488199587494124696400264978591895804557300791015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanP5_exact : (q11EdgeS002G024082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G024082P05AtanP5 = N3.frac (1685159209934360232971093050749207797015080000352528364730051488199587494124696400264978591895804557300791015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_064497e22f59d9c7
  have hBridge2 : q11EdgeS002G024082P05AtanP4 = N3.frac (95788362843480891136776867010654781067449329221200172234940951858363960980383228625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98faa18f8b8e1bbf
  have hBridge3 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132636817805 : Int) * (132636817805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P05AtanDown ^ 2) = (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) := pow_two q11EdgeS002G024082P05AtanDown
  have hBridge10 : (q11EdgeS002G024082P05AtanDown ^ 2) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95788362843480891136776867010654781067449329221200172234940951858363960980383228625390625 : Int) * (17592525437436765018025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1685159209934360232971093050749207797015080000352528364730051488199587494124696400264978591895804557300791015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P05AtanP4 * (q11EdgeS002G024082P05AtanDown ^ 2)) = N3.frac (1685159209934360232971093050749207797015080000352528364730051488199587494124696400264978591895804557300791015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1685159209934360232971093050749207797015080000352528364730051488199587494124696400264978591895804557300791015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1685159209934360232971093050749207797015080000352528364730051488199587494124696400264978591895804557300791015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P05AtanP4 * (q11EdgeS002G024082P05AtanDown ^ 2)) = q11EdgeS002G024082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P05AtanDown ^ 2) 4 q11EdgeS002G024082P05AtanP4 q11EdgeS002G024082P05AtanP5 q11EdgeS002G024082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cecf767719d9dc6d : q11EdgeS002G024082P05AtanP6 = N3.frac (29646206266901074091567176187219832732200957562009586181328233502046593035798480378232907023046769717360300198995234086411211181640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanP6_exact : (q11EdgeS002G024082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G024082P05AtanP6 = N3.frac (29646206266901074091567176187219832732200957562009586181328233502046593035798480378232907023046769717360300198995234086411211181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cecf767719d9dc6d
  have hBridge2 : q11EdgeS002G024082P05AtanP5 = N3.frac (1685159209934360232971093050749207797015080000352528364730051488199587494124696400264978591895804557300791015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_064497e22f59d9c7
  have hBridge3 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132636817805 : Int) * (132636817805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17592525437436765018025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P05AtanDown ^ 2) = (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanDown) := pow_two q11EdgeS002G024082P05AtanDown
  have hBridge10 : (q11EdgeS002G024082P05AtanDown ^ 2) = N3.frac (17592525437436765018025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1685159209934360232971093050749207797015080000352528364730051488199587494124696400264978591895804557300791015625 : Int) * (17592525437436765018025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (29646206266901074091567176187219832732200957562009586181328233502046593035798480378232907023046769717360300198995234086411211181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P05AtanP5 * (q11EdgeS002G024082P05AtanDown ^ 2)) = N3.frac (29646206266901074091567176187219832732200957562009586181328233502046593035798480378232907023046769717360300198995234086411211181640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29646206266901074091567176187219832732200957562009586181328233502046593035798480378232907023046769717360300198995234086411211181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (29646206266901074091567176187219832732200957562009586181328233502046593035798480378232907023046769717360300198995234086411211181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P05AtanP5 * (q11EdgeS002G024082P05AtanDown ^ 2)) = q11EdgeS002G024082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P05AtanDown ^ 2) 5 q11EdgeS002G024082P05AtanP5 q11EdgeS002G024082P05AtanP6 q11EdgeS002G024082P05AtanP5_exact hBridge19
def q11EdgeS002G024082P05AtanSeries : QI := ⟨((3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495 : Rat) / (9009 * 2 ^ 520)), ((3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G024082P05AtanShifted : QI := ⟨((3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495 : Rat) / (9009 * 2 ^ 520)), ((3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G024082P05AtanPositive : QI := ⟨((4278240403921432505818431445777327635720530492862229760485576692736714517876458930521761661173013160648313672601494934615590848162768059220431225827171656669337147368060061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4278240403924634355964620686744889346148540105476621711997077120161312695144661885807493585332046533554588072617110015447159981891185386201704359292276359341065538877324687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G024082P05AtanValue : QI := ⟨((797554917081 : Rat) / 549755813888), ((398777458541 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_4a3227304cf9c816 : q11EdgeS002G024082P05AtanSeries.lo = N3.frac (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a9c15b3a9238593 : q11EdgeS002G024082P05AtanSeries.hi = N3.frac (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanSeries_exact : atser q11EdgeS002G024082P05AtanRatio = q11EdgeS002G024082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082P05AtanRatio q11EdgeS002G024082P05AtanDown q11EdgeS002G024082P05AtanUp q11EdgeS002G024082P05AtanH0 q11EdgeS002G024082P05AtanP6 q11EdgeS002G024082P05AtanSeries
    q11EdgeS002G024082P05AtanDown_exact q11EdgeS002G024082P05AtanUp_exact q11EdgeS002G024082P05AtanH0_exact q11EdgeS002G024082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P05AtanDown = N3.frac (132636817805) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082P05AtanUp = N3.frac (66318408903) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G024082P05AtanH0 = N3.frac (1780893796834173401401520688431917687708200575057728964903492193624249974438601317860539579717507116819783493499791233926793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e7ebf14d3dafe69
  have hBridge7 : q11EdgeS002G024082P05AtanP6 = N3.frac (29646206266901074091567176187219832732200957562009586181328233502046593035798480378232907023046769717360300198995234086411211181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cecf767719d9dc6d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (132636817805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132636817805 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G024082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (132636817805 : Int) * (1780893796834173401401520688431917687708200575057728964903492193624249974438601317860539579717507116819783493499791233926793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (236212086060748943239470631201482437491309487678328224074975733493979426489388670156101280633982264822416474246878211699884177848949365 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanH0) = N3.frac (236212086060748943239470631201482437491309487678328224074975733493979426489388670156101280633982264822416474246878211699884177848949365) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (132636817805 : Int) * (29646206266901074091567176187219832732200957562009586181328233502046593035798480378232907023046769717360300198995234086411211181640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3932178459232406966242001434862611523583513764798802471996278599913451055110184884623545576671359330995309483034236107582649443808646339111328125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanP6) = N3.frac (3932178459232406966242001434862611523583513764798802471996278599913451055110184884623545576671359330995309483034236107582649443808646339111328125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3932178459232406966242001434862611523583513764798802471996278599913451055110184884623545576671359330995309483034236107582649443808646339111328125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3932178459232406966242001434862611523583513764798802471996278599913451055110184884623545576671359330995309483034236107582649443808646339111328125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanP6) / (13 : Rat)) = N3.frac (3932178459232406966242001434862611523583513764798802471996278599913451055110184884623545576671359330995309483034236107582649443808646339111328125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((236212086060748943239470631201482437491309487678328224074975733493979426489388670156101280633982264822416474246878211699884177848949365 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3932178459232406966242001434862611523583513764798802471996278599913451055110184884623545576671359330995309483034236107582649443808646339111328125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanH0) - ((q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanP6) / (13 : Rat))) = N3.frac (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((236212086060748943239470631201482437491309487678328224074975733493979426489388670156101280633982264822416474246878211699884177848949365 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3932178459232406966242001434862611523583513764798802471996278599913451055110184884623545576671359330995309483034236107582649443808646339111328125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3712317566673064112786198612978588265770357428519424190750969095217110642115232470868548355697515841862826704209019206231350375362916187883074850920648448507745 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanH0) + ((q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanP6) / (13 : Rat))) = N3.frac (3712317566673064112786198612978588265770357428519424190750969095217110642115232470868548355697515841862826704209019206231350375362916187883074850920648448507745) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((66318408903 : Int) * 1099511627776 - (132636817805 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G024082P05AtanUp - q11EdgeS002G024082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3712317566673064112786198612978588265770357428519424190750969095217110642115232470868548355697515841862826704209019206231350375362916187883074850920648448507745 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanH0) + ((q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P05AtanUp - q11EdgeS002G024082P05AtanDown)) = N3.frac (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G024082P05AtanSeries.lo = N3.frac (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a3227304cf9c816
  have hBridge52 : q11EdgeS002G024082P05AtanSeries.hi = N3.frac (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a9c15b3a9238593
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanH0) - ((q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanP6) / (13 : Rat))) = q11EdgeS002G024082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanH0) + ((q11EdgeS002G024082P05AtanDown * q11EdgeS002G024082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P05AtanUp - q11EdgeS002G024082P05AtanDown)) = q11EdgeS002G024082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b1d33e8c0552a017 : q11EdgeS002G024082P05AtanShifted.lo = N3.frac (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_345321f13b7e1e92 : q11EdgeS002G024082P05AtanShifted.hi = N3.frac (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanShifted_exact : atanS q11EdgeS002G024082P05AtanReduced = q11EdgeS002G024082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082P05AtanReduced q11EdgeS002G024082P05AtanRatio q11EdgeS002G024082P05AtanIndex q11EdgeS002G024082P05AtanSeries q11EdgeS002G024082P05AtanShifted
    q11EdgeS002G024082P05AtanIndex_exact q11EdgeS002G024082P05AtanRatio_exact q11EdgeS002G024082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P05AtanSeries.lo = N3.frac (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a3227304cf9c816
  have hBridge5 : q11EdgeS002G024082P05AtanSeries.hi = N3.frac (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a9c15b3a9238593
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G024082P05AtanSeries.lo) = N3.frac (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G024082P05AtanSeries.hi) = N3.frac (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G024082P05AtanShifted.lo = N3.frac (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1d33e8c0552a017
  have hBridge17 : q11EdgeS002G024082P05AtanShifted.hi = N3.frac (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_345321f13b7e1e92
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G024082P05AtanSeries.lo) = q11EdgeS002G024082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G024082P05AtanSeries.hi) = q11EdgeS002G024082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G024082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a3dab3c86b7afc0a : q11EdgeS002G024082P05AtanPositive.lo = N3.frac (4278240403921432505818431445777327635720530492862229760485576692736714517876458930521761661173013160648313672601494934615590848162768059220431225827171656669337147368060061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e12da332481454fa : q11EdgeS002G024082P05AtanPositive.hi = N3.frac (4278240403924634355964620686744889346148540105476621711997077120161312695144661885807493585332046533554588072617110015447159981891185386201704359292276359341065538877324687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P05AtanPositive_exact : atanP q11EdgeS002G024082P05AtanMagnitude = q11EdgeS002G024082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082P05AtanMagnitude q11EdgeS002G024082P05AtanReduced q11EdgeS002G024082P05AtanShifted q11EdgeS002G024082P05AtanPositive
    q11EdgeS002G024082P05AtanReduced_exact q11EdgeS002G024082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P05AtanMagnitude = N3.frac (38119642538106492413) (4598467132500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4598467132500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4598467132499999999 rfl
  have hInt7 : (1 : Int) * 4598467132500000000 < (38119642538106492413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33521175405606492412 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082P05AtanShifted.lo = N3.frac (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1d33e8c0552a017
  have hBridge24 : q11EdgeS002G024082P05AtanShifted.hi = N3.frac (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_345321f13b7e1e92
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3712317566701187945475995386991105075213564063767913311418237820315200787164497444863575624169179679545325703377198087053823127628581278695969559082972816703329 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4278240403921432505818431445777327635720530492862229760485576692736714517876458930521761661173013160648313672601494934615590848162768059220431225827171656669337147368060061807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P05AtanShifted.hi) = N3.frac (4278240403921432505818431445777327635720530492862229760485576692736714517876458930521761661173013160648313672601494934615590848162768059220431225827171656669337147368060061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3712317566667614113441702496923376851781637848947737440672957954990923799975752427706165639447427607693560200176259707287864924117806635753956067094640147726495 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4278240403924634355964620686744889346148540105476621711997077120161312695144661885807493585332046533554588072617110015447159981891185386201704359292276359341065538877324687249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P05AtanShifted.lo) = N3.frac (4278240403924634355964620686744889346148540105476621711997077120161312695144661885807493585332046533554588072617110015447159981891185386201704359292276359341065538877324687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082P05AtanPositive.lo = N3.frac (4278240403921432505818431445777327635720530492862229760485576692736714517876458930521761661173013160648313672601494934615590848162768059220431225827171656669337147368060061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3dab3c86b7afc0a
  have hBridge46 : q11EdgeS002G024082P05AtanPositive.hi = N3.frac (4278240403924634355964620686744889346148540105476621711997077120161312695144661885807493585332046533554588072617110015447159981891185386201704359292276359341065538877324687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e12da332481454fa
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4278240403921432505818431445777327635720530492862229760485576692736714517876458930521761661173013160648313672601494934615590848162768059220431225827171656669337147368060061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4278240403921432505818431445777327635720530492862229760485576692736714517876458930521761661173013160648313672601494934615590848162768059220431225827171656669337147368060061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P05AtanShifted.hi) = q11EdgeS002G024082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4278240403924634355964620686744889346148540105476621711997077120161312695144661885807493585332046533554588072617110015447159981891185386201704359292276359341065538877324687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4278240403924634355964620686744889346148540105476621711997077120161312695144661885807493585332046533554588072617110015447159981891185386201704359292276359341065538877324687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P05AtanShifted.lo) = q11EdgeS002G024082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082P05AtanValue_exact : atanI q11EdgeS002G024082P05AtanArgument = q11EdgeS002G024082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082P05AtanArgument q11EdgeS002G024082P05AtanMagnitude q11EdgeS002G024082P05AtanPositive q11EdgeS002G024082P05AtanValue
    q11EdgeS002G024082P05AtanMagnitude_exact q11EdgeS002G024082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P05AtanArgument = N3.frac (38119642538106492413) (4598467132500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4598467132500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4598467132499999999 rfl
  have hInt7 : (0 : Int) * 4598467132500000000 ≤ (38119642538106492413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38119642538106492413 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P05AtanPositive.lo = N3.frac (4278240403921432505818431445777327635720530492862229760485576692736714517876458930521761661173013160648313672601494934615590848162768059220431225827171656669337147368060061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3dab3c86b7afc0a
  have hBridge10 : q11EdgeS002G024082P05AtanPositive.hi = N3.frac (4278240403924634355964620686744889346148540105476621711997077120161312695144661885807493585332046533554588072617110015447159981891185386201704359292276359341065538877324687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e12da332481454fa
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1595109834162 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4278240403921432505818431445777327635720530492862229760485576692736714517876458930521761661173013160648313672601494934615590848162768059220431225827171656669337147368060061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 171287786018202576054336442063115225067050563587508448406130787884117084530250541230405086333741493919678080852963501495193087887875938200012707223116068800112748749737951232 rfl
  have hInt13 : (4278240403921432505818431445777327635720530492862229760485576692736714517876458930521761661173013160648313672601494934615590848162768059220431225827171656669337147368060061807 : Int) * 1099511627776 < ((1595109834162 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2777709812635431634640546155808868851164922255692688620439366405633689852650720765263932939842665561257555732877555366477010738534312212401730963282152769599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G024082P05AtanPositive.lo) = N3.frac (1595109834162) 1099511627776 := root129_rdn_cert (1595109834162 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1595109834164 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4278240403924634355964620686744889346148540105476621711997077120161312695144661885807493585332046533554588072617110015447159981891185386201704359292276359341065538877324687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 742761653495924264941135290622733978260355355190409921300326985250742439898130354403430799042715883629141610094838547533348358888155032671639965582427154105878453218101428223 rfl
  have hInt17 : (4278240403924634355964620686744889346148540105476621711997077120161312695144661885807493585332046533554588072617110015447159981891185386201704359292276359341065538877324687249 : Int) * 1099511627776 ≤ (1595109834164 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2206235945157709945753747307249250097971617464089787147545170208267064497282840952090907227133691171548092203635680320438855467534033117930103704922841684294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G024082P05AtanPositive.hi) = N3.frac (1595109834164) 1099511627776 := root129_rup_cert (1595109834164 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082P05AtanValue.lo = N3.frac (797554917081) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G024082P05AtanValue.hi = N3.frac (398777458541) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1595109834162 : Int) * 549755813888 = (797554917081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082P05AtanPositive.lo) = q11EdgeS002G024082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1595109834164 : Int) * 274877906944 = (398777458541 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082P05AtanPositive.hi) = q11EdgeS002G024082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082P05 : EV := ⟨⟨((-167554480181 : Rat) / 274877906944), ((-670217920721 : Rat) / 1099511627776)⟩, ⟨((929409590181 : Rat) / 2199023255552), ((929409590183 : Rat) / 2199023255552)⟩, ⟨((797554917081 : Rat) / 549755813888), ((398777458541 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G024082P05AtU_exact : edge q11EdgeS002G024082P05U q11EdgeS002G024082Y = q11EdgeS002G024082P05 := by
  refine q11Edge082_exact q11EdgeS002G024082P05U q11EdgeS002G024082Y q11EdgeS002G024082P05LogArgument q11EdgeS002G024082P05AtanArgument q11EdgeS002G024082P05LogValue q11EdgeS002G024082P05AtanValue q11EdgeS002G024082P05
    q11EdgeS002G024082P05LogArgument_exact q11EdgeS002G024082P05AtanArgument_exact q11EdgeS002G024082P05LogValue_exact q11EdgeS002G024082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P05U = N3.frac (38119642538106492413) (25161292881285122500) := rfl
  have hBridge5 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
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
  have hInt17 : 0 < (25161292881285122500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25161292881285122499 rfl
  have hInt18 : (0 : Int) * 25161292881285122500 ≤ (38119642538106492413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38119642538106492413 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082P05LogValue.lo = N3.frac (929409590181) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G024082P05LogValue.hi = N3.frac (929409590183) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (929409590181 : Int) * (2199023255552 : Int) = (929409590181 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.lo) = N3.frac (929409590181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (929409590183 : Int) * (2199023255552 : Int) = (929409590183 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.hi) = N3.frac (929409590183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082P05AtanValue.lo = N3.frac (797554917081) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G024082P05AtanValue.hi = N3.frac (398777458541) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((929409590181 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1269613665371 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1269613665371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38119642538106492413 : Int) * (-1269613665371 : Int) * (55330268185700972333493125120000 : Int) = (-48397219085437673374401132330223 : Int) * 25161292881285122500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.lo) - (1 : Rat))) = N3.frac (-48397219085437673374401132330223) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86453544040157769271083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (797554917081 : Int) * (86453544040157769271083008 : Int) = (22922062953504633376453125 : Int) * 10064517152514049 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082P05AtanValue.lo) = N3.frac (22922062953504633376453125) (86453544040157769271083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86453544040157769271083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-48397219085437673374401132330223 : Int) * 86453544040157769271083008 + (22922062953504633376453125 : Int) * 55330268185700972333493125120000) * (55330268185700972333493125120000 : Int) = (-33727098795194708013471132330223 : Int) * 55330268185700972333493125120000 * 86453544040157769271083008 := rfl
  have hBridge57 : ((q11EdgeS002G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P05AtanValue.lo)) = N3.frac (-33727098795194708013471132330223) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((929409590183 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1269613665369 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1269613665369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (102274063189835438694072320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (38119642538106492413 : Int) * (-1269613665369 : Int) * (102274063189835438694072320000 : Int) = (-89458815314900987226108908217 : Int) * 25161292881285122500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.hi) - (1 : Rat))) = N3.frac (-89458815314900987226108908217) (102274063189835438694072320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43226772020078884635541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (398777458541 : Int) * (43226772020078884635541504 : Int) = (11461031476766686898015625 : Int) * 10064517152514049 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082P05AtanValue.hi) = N3.frac (11461031476766686898015625) (43226772020078884635541504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (102274063189835438694072320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43226772020078884635541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-89458815314900987226108908217 : Int) * 43226772020078884635541504 + (11461031476766686898015625 : Int) * 102274063189835438694072320000) * (55330268185700972333493125120000 : Int) = (-33727098795100074859864919345397 : Int) * 102274063189835438694072320000 * 43226772020078884635541504 := rfl
  have hBridge77 : ((q11EdgeS002G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P05AtanValue.hi)) = N3.frac (-33727098795100074859864919345397) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55330268185700972333493125120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-670217920724 : Int) * 55330268185700972333493125120000 ≤ (-33727098795194708013471132330223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55291731026136577285782295805952 rfl
  have hInt80 : (-33727098795194708013471132330223 : Int) * 1099511627776 < ((-670217920724 : Int)+1) * 55330268185700972333493125120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38537159564395047710829314047 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P05AtanValue.lo))) = N3.frac (-670217920724) 1099511627776 := root129_rdn_cert (-670217920724 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55330268185700972333493125120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-670217920721 : Int)-1) * 55330268185700972333493125120000 < (-33727098795100074859864919345397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48681447417878116071778893692927 rfl
  have hInt84 : (-33727098795100074859864919345397 : Int) * 1099511627776 ≤ (-670217920721 : Int) * 55330268185700972333493125120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6648820767822856261714231427072 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P05AtanValue.hi))) = N3.frac (-670217920721) 1099511627776 := root129_rup_cert (-670217920721 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082P05.g.lo = N3.frac (-167554480181) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-670217920724 : Int) * 274877906944 = (-167554480181 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P05AtanValue.lo))) = q11EdgeS002G024082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082P05.g.hi = N3.frac (-670217920721) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-670217920721 : Int) * 1099511627776 = (-670217920721 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P05AtanValue.hi))) = q11EdgeS002G024082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082P05.l.lo = N3.frac (929409590181) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (929409590181 : Int) * 2199023255552 = (929409590181 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.lo) = q11EdgeS002G024082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082P05.l.hi = N3.frac (929409590183) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (929409590183 : Int) * 2199023255552 = (929409590183 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P05LogValue.hi) = q11EdgeS002G024082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082P05.a.lo = N3.frac (797554917081) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (797554917081 : Int) * 549755813888 = (797554917081 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G024082P05AtanValue.lo = q11EdgeS002G024082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082P05.a.hi = N3.frac (398777458541) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (398777458541 : Int) * 274877906944 = (398777458541 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G024082P05AtanValue.hi = q11EdgeS002G024082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082P05_exact : edge (q11EdgeS002G024082X - pinnedEdge 5) q11EdgeS002G024082Y = q11EdgeS002G024082P05 := by
  rw [q11EdgeS002G024082P05U_exact]
  exact q11EdgeS002G024082P05AtU_exact

end Li2Lean.P0.Q11Data
end
