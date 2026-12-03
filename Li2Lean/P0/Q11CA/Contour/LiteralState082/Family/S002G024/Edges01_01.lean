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
def q11EdgeS002G024082P01U : Rat := ((50700288978749053663 : Rat) / 25161292881285122500)
def q11EdgeS002G024082P01LogArgument : Rat := ((2591665202497345531389069934218053717569 : Rat) / 633090659457809381620007139840006250000)
def q11EdgeS002G024082P01AtanArgument : Rat := ((50700288978749053663 : Rat) / 4598467132500000000)
theorem q11EdgeS002G024082P01U_exact : q11EdgeS002G024082X - pinnedEdge 1 = q11EdgeS002G024082P01U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 32 - (12 : Int) * 50322585762570245000) * (25161292881285122500 : Int) = (50700288978749053663 : Int) * 50322585762570245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G024082X - pinnedEdge 1) = N3.frac (50700288978749053663) (25161292881285122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082P01U = N3.frac (50700288978749053663) (25161292881285122500) := rfl
  have hInt9 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (50700288978749053663 : Int) * 25161292881285122500 = (50700288978749053663 : Int) * 25161292881285122500 := rfl
  have hBridge12 : (q11EdgeS002G024082X - pinnedEdge 1) = q11EdgeS002G024082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082P01LogArgument_exact : q11EdgeS002G024082P01U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082P01LogArgument := by
  have hBridge1 : q11EdgeS002G024082P01U = N3.frac (50700288978749053663) (25161292881285122500) := rfl
  have hInt2 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50700288978749053663 : Int) * (50700288978749053663 : Int) * (633090659457809381620007139840006250000 : Int) = (2570519302528662758832819934218053717569 : Int) * 25161292881285122500 * 25161292881285122500 := rfl
  have hBridge6 : (q11EdgeS002G024082P01U * q11EdgeS002G024082P01U) = N3.frac (2570519302528662758832819934218053717569) (633090659457809381620007139840006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01U ^ 2) = (q11EdgeS002G024082P01U * q11EdgeS002G024082P01U) := pow_two q11EdgeS002G024082P01U
  have hBridge8 : (q11EdgeS002G024082P01U ^ 2) = N3.frac (2570519302528662758832819934218053717569) (633090659457809381620007139840006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2570519302528662758832819934218053717569 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 633090659457809381620007139840006250000) * (633090659457809381620007139840006250000 : Int) = (2591665202497345531389069934218053717569 : Int) * 633090659457809381620007139840006250000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082P01U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (2591665202497345531389069934218053717569) (633090659457809381620007139840006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082P01LogArgument = N3.frac (2591665202497345531389069934218053717569) (633090659457809381620007139840006250000) := rfl
  have hInt23 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2591665202497345531389069934218053717569 : Int) * 633090659457809381620007139840006250000 = (2591665202497345531389069934218053717569 : Int) * 633090659457809381620007139840006250000 := rfl
  have hBridge26 : ((q11EdgeS002G024082P01U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082P01AtanArgument_exact : q11EdgeS002G024082P01U / q11EdgeS002G024082Y = q11EdgeS002G024082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G024082P01U = N3.frac (50700288978749053663) (25161292881285122500) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4598467132500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50700288978749053663 : Int) * 10064517152514049 * (4598467132500000000 : Int) = (50700288978749053663 : Int) * 25161292881285122500 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082P01U / q11EdgeS002G024082Y) = N3.frac (50700288978749053663) (4598467132500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082P01AtanArgument = N3.frac (50700288978749053663) (4598467132500000000) := rfl
  have hInt10 : (4598467132500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4598467132500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50700288978749053663 : Int) * 4598467132500000000 = (50700288978749053663 : Int) * 4598467132500000000 := rfl
  have hBridge13 : (q11EdgeS002G024082P01U / q11EdgeS002G024082Y) = q11EdgeS002G024082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082P01LogK : Int := 2
def q11EdgeS002G024082P01LogDown : Rat := ((562629929631 : Rat) / 549755813888)
def q11EdgeS002G024082P01LogUp : Rat := ((1125259859263 : Rat) / 1099511627776)
def q11EdgeS002G024082P01LogY : Rat := ((12874115743 : Rat) / 1112385743519)
theorem q11EdgeS002G024082P01LogK_exact : logRed q11EdgeS002G024082P01LogArgument = q11EdgeS002G024082P01LogK := by
  have hBridge1 : q11EdgeS002G024082P01LogArgument = N3.frac (2591665202497345531389069934218053717569) (633090659457809381620007139840006250000) := rfl
  have hInt2 : (633090659457809381620007139840006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-260412086314201921985143574726496725471 : Int) * 2591665202497345531389069934218053717569 + (1066041541330352385187854360128434524282 : Int) * 633090659457809381620007139840006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082P01LogArgument.num = (2591665202497345531389069934218053717569 : Int) ∧ q11EdgeS002G024082P01LogArgument.den = (633090659457809381620007139840006250000 : Nat) := N3.canonical hInt2 (-260412086314201921985143574726496725471) (1066041541330352385187854360128434524282) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2591665202497345531389069934218053717569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2591665202497345531389069934218053717569 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2591665202497345531389069934218053717569 = 130 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2591665202497345531389069934218053717569 : Int) * 1 * (2532362637831237526480028559360025000000 : Int) = (2591665202497345531389069934218053717569 : Int) * 633090659457809381620007139840006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082P01LogArgument / pow2z (2 : Int)) = N3.frac (2591665202497345531389069934218053717569) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (2591665202497345531389069934218053717569 : Int) * 3 ≤ (4 : Int) * 2532362637831237526480028559360025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2354454943832913511752904434785938847293 rfl
  have hBridge42 : (q11EdgeS002G024082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt45 : (2 : Int) * 2532362637831237526480028559360025000000 ≤ (2591665202497345531389069934218053717569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2710270331829561541207152683934111152707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G024082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G024082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2591665202497345531389069934218053717569 : Int) - (Nat.log2 633090659457809381620007139840006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G024082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G024082P01LogDown_exact : rdn (q11EdgeS002G024082P01LogArgument / pow2z q11EdgeS002G024082P01LogK) = q11EdgeS002G024082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G024082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P01LogArgument = N3.frac (2591665202497345531389069934218053717569) (633090659457809381620007139840006250000) := rfl
  have hInt10 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2591665202497345531389069934218053717569 : Int) * 1 * (2532362637831237526480028559360025000000 : Int) = (2591665202497345531389069934218053717569 : Int) * 633090659457809381620007139840006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P01LogArgument / pow2z q11EdgeS002G024082P01LogK) = N3.frac (2591665202497345531389069934218053717569) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2532362637831237526480028559360025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1125259859262 : Int) * 2532362637831237526480028559360025000000 ≤ (2591665202497345531389069934218053717569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1947629582506050787591140442097809596544 rfl
  have hInt18 : (2591665202497345531389069934218053717569 : Int) * 1099511627776 < ((1125259859262 : Int)+1) * 2532362637831237526480028559360025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584733055325186738888888117262215403455 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082P01LogArgument / pow2z q11EdgeS002G024082P01LogK)) = N3.frac (1125259859262) 1099511627776 := root129_rdn_cert (1125259859262 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P01LogDown = N3.frac (562629929631) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125259859262 : Int) * 549755813888 = (562629929631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082P01LogArgument / pow2z q11EdgeS002G024082P01LogK)) = q11EdgeS002G024082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P01LogUp_exact : rup (q11EdgeS002G024082P01LogArgument / pow2z q11EdgeS002G024082P01LogK) = q11EdgeS002G024082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G024082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P01LogArgument = N3.frac (2591665202497345531389069934218053717569) (633090659457809381620007139840006250000) := rfl
  have hInt10 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2591665202497345531389069934218053717569 : Int) * 1 * (2532362637831237526480028559360025000000 : Int) = (2591665202497345531389069934218053717569 : Int) * 633090659457809381620007139840006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P01LogArgument / pow2z q11EdgeS002G024082P01LogK) = N3.frac (2591665202497345531389069934218053717569) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2532362637831237526480028559360025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1125259859263 : Int)-1) * 2532362637831237526480028559360025000000 < (2591665202497345531389069934218053717569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1947629582506050787591140442097809596543 rfl
  have hInt18 : (2591665202497345531389069934218053717569 : Int) * 1099511627776 ≤ (1125259859263 : Int) * 2532362637831237526480028559360025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584733055325186738888888117262215403456 rfl
  have hBridge19 : (rup (q11EdgeS002G024082P01LogArgument / pow2z q11EdgeS002G024082P01LogK)) = N3.frac (1125259859263) 1099511627776 := root129_rup_cert (1125259859263 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P01LogUp = N3.frac (1125259859263) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125259859263 : Int) * 1099511627776 = (1125259859263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082P01LogArgument / pow2z q11EdgeS002G024082P01LogK)) = q11EdgeS002G024082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P01LogY_exact : logCoordinate q11EdgeS002G024082P01LogDown = q11EdgeS002G024082P01LogY := by
  have hBridge1 : q11EdgeS002G024082P01LogDown = N3.frac (562629929631) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((562629929631 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (12874115743 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082P01LogDown - (1 : Rat)) = N3.frac (12874115743) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((562629929631 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1112385743519 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082P01LogDown + (1 : Rat)) = N3.frac (1112385743519) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12874115743 : Int) * 549755813888 * (1112385743519 : Int) = (12874115743 : Int) * 549755813888 * (1112385743519 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082P01LogDown - (1 : Rat)) / (q11EdgeS002G024082P01LogDown + (1 : Rat))) = N3.frac (12874115743) (1112385743519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082P01LogDown = ((q11EdgeS002G024082P01LogDown - (1 : Rat)) / (q11EdgeS002G024082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082P01LogDown = N3.frac (12874115743) (1112385743519) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt23 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12874115743 : Int) * 1112385743519 = (12874115743 : Int) * 1112385743519 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082P01LogDown = q11EdgeS002G024082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082P01LogH0 : Rat := ((10052562293631333658159512136097667702742750463638415318962158237121754810598400296912614362395234524844451076171592085173868 : Rat) / 10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465)
def q11EdgeS002G024082P01LogH1 : Rat := ((2708071975673636216918502517785547752392369376322877143912517858694354715035111230465360624454302947 : Rat) / 8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065)
def q11EdgeS002G024082P01LogH2 : Rat := ((1313128639202483309433145776260621135042541486070902053454252990053408595808 : Rat) / 6565015026397002759680026817807466138362097373391890162886605799301576862665)
def q11EdgeS002G024082P01LogH3 : Rat := ((151601011338097193110664411442316927771168115850095 : Rat) / 1061096523446339666061909438637074438839870701350453)
def q11EdgeS002G024082P01LogH4 : Rat := ((13612914151932980399515412 : Rat) / 122502802196047526599832739)
def q11EdgeS002G024082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P01LogP1 : Rat := ((165742856164160442049 : Rat) / 1237402042384318450503361)
def q11EdgeS002G024082P01LogP2 : Rat := ((27470694369453577041796154621723087318401 : Rat) / 1531163814496882635009970329923628338874272296321)
def q11EdgeS002G024082P01LogP3 : Rat := ((4553071345605956349405800566587518624939579485513734171843649 : Rat) / 1894665231283406279849935589554824282355583657544557045566119999798434881)
def q11EdgeS002G024082P01LogP4 : Rat := ((754639049139928460737160336958488030346420448284158933124267764232074349153196801 : Rat) / 2344462626824644017311364549759853584747073474458629759872647848901459300003169537110394430135041)
def q11EdgeS002G024082P01LogP5 : Rat := ((125076031377457966612508508948270540907525581699760508529069416178410674258770255509026411673652685249 : Rat) / 2901042842726518726948452506515209863733569343867751889400310937792671747848711526478787413572905756801279498553654372801)
def q11EdgeS002G024082P01LogP6 : Rat := ((20730458678178034006967899770413995632400085873403378322228873937227460818988513732495641809717389255201409880971701635201 : Rat) / 3589756338634203410437776837696404679560500808437355501314867519477101381354660691384053307261348918683195653456444077016353199704068497197484161)
theorem q11EdgeS002G024082P01LogH6_exact : hsum (q11EdgeS002G024082P01LogY ^ 2) 6 0 = q11EdgeS002G024082P01LogH6 := by
  have hBridge1 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt2 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge6 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge8 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082P01LogH5_exact : hsum (q11EdgeS002G024082P01LogY ^ 2) 5 1 = q11EdgeS002G024082P01LogH5 := by
  have hBridge1 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt2 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge6 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge8 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165742856164160442049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1237402042384318450503361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH6)) = q11EdgeS002G024082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P01LogY ^ 2) 5 0 q11EdgeS002G024082P01LogH6 q11EdgeS002G024082P01LogH5 q11EdgeS002G024082P01LogH6_exact hBridge32
theorem q11EdgeS002G024082P01LogH4_exact : hsum (q11EdgeS002G024082P01LogY ^ 2) 4 2 = q11EdgeS002G024082P01LogH4 := by
  have hBridge1 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt2 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge6 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge8 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P01LogH4 = N3.frac (13612914151932980399515412) (122502802196047526599832739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13611422466227502955536971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165742856164160442049 : Int) * (1 : Int) * (13611422466227502955536971 : Int) = (165742856164160442049 : Int) * 1237402042384318450503361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH5) = N3.frac (165742856164160442049) (13611422466227502955536971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13611422466227502955536971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122502802196047526599832739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13611422466227502955536971 + (165742856164160442049 : Int) * 9) * (122502802196047526599832739 : Int) = (13612914151932980399515412 : Int) * 9 * 13611422466227502955536971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH5)) = N3.frac (13612914151932980399515412) (122502802196047526599832739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122502802196047526599832739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122502802196047526599832739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13612914151932980399515412 : Int) * 122502802196047526599832739 = (13612914151932980399515412 : Int) * 122502802196047526599832739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH5)) = q11EdgeS002G024082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P01LogY ^ 2) 4 1 q11EdgeS002G024082P01LogH5 q11EdgeS002G024082P01LogH4 q11EdgeS002G024082P01LogH5_exact hBridge32
theorem q11EdgeS002G024082P01LogH3_exact : hsum (q11EdgeS002G024082P01LogY ^ 2) 3 3 = q11EdgeS002G024082P01LogH3 := by
  have hBridge1 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt2 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge6 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge8 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P01LogH3 = N3.frac (151601011338097193110664411442316927771168115850095) (1061096523446339666061909438637074438839870701350453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P01LogH4 = N3.frac (13612914151932980399515412) (122502802196047526599832739) := rfl
  have hInt19 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122502802196047526599832739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151585217635191380865987062662439205548552957335779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165742856164160442049 : Int) * (13612914151932980399515412 : Int) * (151585217635191380865987062662439205548552957335779 : Int) = (2256243272258892096764111411103174659308359188 : Int) * 1237402042384318450503361 * 122502802196047526599832739 := rfl
  have hBridge23 : ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH4) = N3.frac (2256243272258892096764111411103174659308359188) (151585217635191380865987062662439205548552957335779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151585217635191380865987062662439205548552957335779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1061096523446339666061909438637074438839870701350453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151585217635191380865987062662439205548552957335779 + (2256243272258892096764111411103174659308359188 : Int) * 7) * (1061096523446339666061909438637074438839870701350453 : Int) = (151601011338097193110664411442316927771168115850095 : Int) * 7 * 151585217635191380865987062662439205548552957335779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH4)) = N3.frac (151601011338097193110664411442316927771168115850095) (1061096523446339666061909438637074438839870701350453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1061096523446339666061909438637074438839870701350453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1061096523446339666061909438637074438839870701350453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151601011338097193110664411442316927771168115850095 : Int) * 1061096523446339666061909438637074438839870701350453 = (151601011338097193110664411442316927771168115850095 : Int) * 1061096523446339666061909438637074438839870701350453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH4)) = q11EdgeS002G024082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P01LogY ^ 2) 3 2 q11EdgeS002G024082P01LogH4 q11EdgeS002G024082P01LogH3 q11EdgeS002G024082P01LogH4_exact hBridge32
theorem q11EdgeS002G024082P01LogH2_exact : hsum (q11EdgeS002G024082P01LogY ^ 2) 2 4 = q11EdgeS002G024082P01LogH2 := by
  have hBridge1 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt2 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge6 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge8 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P01LogH2 = N3.frac (1313128639202483309433145776260621135042541486070902053454252990053408595808) (6565015026397002759680026817807466138362097373391890162886605799301576862665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P01LogH3 = N3.frac (151601011338097193110664411442316927771168115850095) (1061096523446339666061909438637074438839870701350453) := rfl
  have hInt19 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1061096523446339666061909438637074438839870701350453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1313003005279400551936005363561493227672419474678378032577321159860315372533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165742856164160442049 : Int) * (151601011338097193110664411442316927771168115850095 : Int) * (1313003005279400551936005363561493227672419474678378032577321159860315372533 : Int) = (25126784616551499428082539825581474024402278504804175386366038618644655 : Int) * 1237402042384318450503361 * 1061096523446339666061909438637074438839870701350453 := rfl
  have hBridge23 : ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH3) = N3.frac (25126784616551499428082539825581474024402278504804175386366038618644655) (1313003005279400551936005363561493227672419474678378032577321159860315372533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1313003005279400551936005363561493227672419474678378032577321159860315372533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6565015026397002759680026817807466138362097373391890162886605799301576862665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1313003005279400551936005363561493227672419474678378032577321159860315372533 + (25126784616551499428082539825581474024402278504804175386366038618644655 : Int) * 5) * (6565015026397002759680026817807466138362097373391890162886605799301576862665 : Int) = (1313128639202483309433145776260621135042541486070902053454252990053408595808 : Int) * 5 * 1313003005279400551936005363561493227672419474678378032577321159860315372533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH3)) = N3.frac (1313128639202483309433145776260621135042541486070902053454252990053408595808) (6565015026397002759680026817807466138362097373391890162886605799301576862665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6565015026397002759680026817807466138362097373391890162886605799301576862665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6565015026397002759680026817807466138362097373391890162886605799301576862665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1313128639202483309433145776260621135042541486070902053454252990053408595808 : Int) * 6565015026397002759680026817807466138362097373391890162886605799301576862665 = (1313128639202483309433145776260621135042541486070902053454252990053408595808 : Int) * 6565015026397002759680026817807466138362097373391890162886605799301576862665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH3)) = q11EdgeS002G024082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P01LogY ^ 2) 2 3 q11EdgeS002G024082P01LogH3 q11EdgeS002G024082P01LogH2 q11EdgeS002G024082P01LogH3_exact hBridge32
theorem q11EdgeS002G024082P01LogH1_exact : hsum (q11EdgeS002G024082P01LogY ^ 2) 1 5 = q11EdgeS002G024082P01LogH1 := by
  have hBridge1 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt2 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge6 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge8 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P01LogH1 = N3.frac (2708071975673636216918502517785547752392369376322877143912517858694354715035111230465360624454302947) (8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P01LogH2 = N3.frac (1313128639202483309433145776260621135042541486070902053454252990053408595808) (6565015026397002759680026817807466138362097373391890162886605799301576862665) := rfl
  have hInt19 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6565015026397002759680026817807466138362097373391890162886605799301576862665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165742856164160442049 : Int) * (1313128639202483309433145776260621135042541486070902053454252990053408595808 : Int) * (8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065 : Int) = (217641691172376923876462812916862009499513323159771259609593213169223531450415102855057648330592 : Int) * 1237402042384318450503361 * 6565015026397002759680026817807466138362097373391890162886605799301576862665 := rfl
  have hBridge23 : ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH2) = N3.frac (217641691172376923876462812916862009499513323159771259609593213169223531450415102855057648330592) (8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065 + (217641691172376923876462812916862009499513323159771259609593213169223531450415102855057648330592 : Int) * 3) * (8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065 : Int) = (2708071975673636216918502517785547752392369376322877143912517858694354715035111230465360624454302947 : Int) * 3 * 8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH2)) = N3.frac (2708071975673636216918502517785547752392369376322877143912517858694354715035111230465360624454302947) (8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2708071975673636216918502517785547752392369376322877143912517858694354715035111230465360624454302947 : Int) * 8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065 = (2708071975673636216918502517785547752392369376322877143912517858694354715035111230465360624454302947 : Int) * 8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH2)) = q11EdgeS002G024082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P01LogY ^ 2) 1 4 q11EdgeS002G024082P01LogH2 q11EdgeS002G024082P01LogH1 q11EdgeS002G024082P01LogH2_exact hBridge32
theorem q11EdgeS002G024082P01LogH0_exact : hsum (q11EdgeS002G024082P01LogY ^ 2) 0 6 = q11EdgeS002G024082P01LogH0 := by
  have hBridge1 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt2 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge6 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge8 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P01LogH0 = N3.frac (10052562293631333658159512136097667702742750463638415318962158237121754810598400296912614362395234524844451076171592085173868) (10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P01LogH1 = N3.frac (2708071975673636216918502517785547752392369376322877143912517858694354715035111230465360624454302947) (8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065) := rfl
  have hInt19 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165742856164160442049 : Int) * (2708071975673636216918502517785547752392369376322877143912517858694354715035111230465360624454302947 : Int) * (10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465 : Int) = (448843583946269283124201022465524905932687136655022190080837670147204302614857663615974365116077528017613683179683418403 : Int) * 1237402042384318450503361 * 8123563001947391519983878164917892671148609588999152117958724796443556474510982446087516700417917065 := rfl
  have hBridge23 : ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH1) = N3.frac (448843583946269283124201022465524905932687136655022190080837670147204302614857663615974365116077528017613683179683418403) (10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465 + (448843583946269283124201022465524905932687136655022190080837670147204302614857663615974365116077528017613683179683418403 : Int) * 1) * (10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465 : Int) = (10052562293631333658159512136097667702742750463638415318962158237121754810598400296912614362395234524844451076171592085173868 : Int) * 1 * 10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH1)) = N3.frac (10052562293631333658159512136097667702742750463638415318962158237121754810598400296912614362395234524844451076171592085173868) (10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10052562293631333658159512136097667702742750463638415318962158237121754810598400296912614362395234524844451076171592085173868 : Int) * 10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465 = (10052562293631333658159512136097667702742750463638415318962158237121754810598400296912614362395234524844451076171592085173868 : Int) * 10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P01LogY ^ 2) * q11EdgeS002G024082P01LogH1)) = q11EdgeS002G024082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P01LogY ^ 2) 0 5 q11EdgeS002G024082P01LogH1 q11EdgeS002G024082P01LogH0 q11EdgeS002G024082P01LogH1_exact hBridge32
theorem q11EdgeS002G024082P01LogP0_exact : (q11EdgeS002G024082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P01LogP0 := by
  have hBridge1 : q11EdgeS002G024082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082P01LogP1_exact : (q11EdgeS002G024082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P01LogP1 := by
  have hBridge1 : q11EdgeS002G024082P01LogP1 = N3.frac (165742856164160442049) (1237402042384318450503361) := rfl
  have hBridge2 : q11EdgeS002G024082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt4 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge8 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge10 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (165742856164160442049 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1 * 1237402042384318450503361 := rfl
  have hBridge15 : (q11EdgeS002G024082P01LogP0 * (q11EdgeS002G024082P01LogY ^ 2)) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165742856164160442049 : Int) * 1237402042384318450503361 = (165742856164160442049 : Int) * 1237402042384318450503361 := rfl
  have hBridge19 : (q11EdgeS002G024082P01LogP0 * (q11EdgeS002G024082P01LogY ^ 2)) = q11EdgeS002G024082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P01LogY ^ 2) 0 q11EdgeS002G024082P01LogP0 q11EdgeS002G024082P01LogP1 q11EdgeS002G024082P01LogP0_exact hBridge19
theorem q11EdgeS002G024082P01LogP2_exact : (q11EdgeS002G024082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P01LogP2 := by
  have hBridge1 : q11EdgeS002G024082P01LogP2 = N3.frac (27470694369453577041796154621723087318401) (1531163814496882635009970329923628338874272296321) := rfl
  have hBridge2 : q11EdgeS002G024082P01LogP1 = N3.frac (165742856164160442049) (1237402042384318450503361) := rfl
  have hBridge3 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt4 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge8 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge10 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge9.trans hBridge8
  have hInt11 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1531163814496882635009970329923628338874272296321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (165742856164160442049 : Int) * (165742856164160442049 : Int) * (1531163814496882635009970329923628338874272296321 : Int) = (27470694369453577041796154621723087318401 : Int) * 1237402042384318450503361 * 1237402042384318450503361 := rfl
  have hBridge15 : (q11EdgeS002G024082P01LogP1 * (q11EdgeS002G024082P01LogY ^ 2)) = N3.frac (27470694369453577041796154621723087318401) (1531163814496882635009970329923628338874272296321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1531163814496882635009970329923628338874272296321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1531163814496882635009970329923628338874272296321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27470694369453577041796154621723087318401 : Int) * 1531163814496882635009970329923628338874272296321 = (27470694369453577041796154621723087318401 : Int) * 1531163814496882635009970329923628338874272296321 := rfl
  have hBridge19 : (q11EdgeS002G024082P01LogP1 * (q11EdgeS002G024082P01LogY ^ 2)) = q11EdgeS002G024082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P01LogY ^ 2) 1 q11EdgeS002G024082P01LogP1 q11EdgeS002G024082P01LogP2 q11EdgeS002G024082P01LogP1_exact hBridge19
theorem q11EdgeS002G024082P01LogP3_exact : (q11EdgeS002G024082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P01LogP3 := by
  have hBridge1 : q11EdgeS002G024082P01LogP3 = N3.frac (4553071345605956349405800566587518624939579485513734171843649) (1894665231283406279849935589554824282355583657544557045566119999798434881) := rfl
  have hBridge2 : q11EdgeS002G024082P01LogP2 = N3.frac (27470694369453577041796154621723087318401) (1531163814496882635009970329923628338874272296321) := rfl
  have hBridge3 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt4 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge8 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge10 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge9.trans hBridge8
  have hInt11 : (1531163814496882635009970329923628338874272296321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1894665231283406279849935589554824282355583657544557045566119999798434881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27470694369453577041796154621723087318401 : Int) * (165742856164160442049 : Int) * (1894665231283406279849935589554824282355583657544557045566119999798434881 : Int) = (4553071345605956349405800566587518624939579485513734171843649 : Int) * 1531163814496882635009970329923628338874272296321 * 1237402042384318450503361 := rfl
  have hBridge15 : (q11EdgeS002G024082P01LogP2 * (q11EdgeS002G024082P01LogY ^ 2)) = N3.frac (4553071345605956349405800566587518624939579485513734171843649) (1894665231283406279849935589554824282355583657544557045566119999798434881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1894665231283406279849935589554824282355583657544557045566119999798434881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894665231283406279849935589554824282355583657544557045566119999798434881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4553071345605956349405800566587518624939579485513734171843649 : Int) * 1894665231283406279849935589554824282355583657544557045566119999798434881 = (4553071345605956349405800566587518624939579485513734171843649 : Int) * 1894665231283406279849935589554824282355583657544557045566119999798434881 := rfl
  have hBridge19 : (q11EdgeS002G024082P01LogP2 * (q11EdgeS002G024082P01LogY ^ 2)) = q11EdgeS002G024082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P01LogY ^ 2) 2 q11EdgeS002G024082P01LogP2 q11EdgeS002G024082P01LogP3 q11EdgeS002G024082P01LogP2_exact hBridge19
theorem q11EdgeS002G024082P01LogP4_exact : (q11EdgeS002G024082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P01LogP4 := by
  have hBridge1 : q11EdgeS002G024082P01LogP4 = N3.frac (754639049139928460737160336958488030346420448284158933124267764232074349153196801) (2344462626824644017311364549759853584747073474458629759872647848901459300003169537110394430135041) := rfl
  have hBridge2 : q11EdgeS002G024082P01LogP3 = N3.frac (4553071345605956349405800566587518624939579485513734171843649) (1894665231283406279849935589554824282355583657544557045566119999798434881) := rfl
  have hBridge3 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt4 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge8 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge10 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge9.trans hBridge8
  have hInt11 : (1894665231283406279849935589554824282355583657544557045566119999798434881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2344462626824644017311364549759853584747073474458629759872647848901459300003169537110394430135041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4553071345605956349405800566587518624939579485513734171843649 : Int) * (165742856164160442049 : Int) * (2344462626824644017311364549759853584747073474458629759872647848901459300003169537110394430135041 : Int) = (754639049139928460737160336958488030346420448284158933124267764232074349153196801 : Int) * 1894665231283406279849935589554824282355583657544557045566119999798434881 * 1237402042384318450503361 := rfl
  have hBridge15 : (q11EdgeS002G024082P01LogP3 * (q11EdgeS002G024082P01LogY ^ 2)) = N3.frac (754639049139928460737160336958488030346420448284158933124267764232074349153196801) (2344462626824644017311364549759853584747073474458629759872647848901459300003169537110394430135041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2344462626824644017311364549759853584747073474458629759872647848901459300003169537110394430135041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2344462626824644017311364549759853584747073474458629759872647848901459300003169537110394430135041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (754639049139928460737160336958488030346420448284158933124267764232074349153196801 : Int) * 2344462626824644017311364549759853584747073474458629759872647848901459300003169537110394430135041 = (754639049139928460737160336958488030346420448284158933124267764232074349153196801 : Int) * 2344462626824644017311364549759853584747073474458629759872647848901459300003169537110394430135041 := rfl
  have hBridge19 : (q11EdgeS002G024082P01LogP3 * (q11EdgeS002G024082P01LogY ^ 2)) = q11EdgeS002G024082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P01LogY ^ 2) 3 q11EdgeS002G024082P01LogP3 q11EdgeS002G024082P01LogP4 q11EdgeS002G024082P01LogP3_exact hBridge19
theorem q11EdgeS002G024082P01LogP5_exact : (q11EdgeS002G024082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P01LogP5 := by
  have hBridge1 : q11EdgeS002G024082P01LogP5 = N3.frac (125076031377457966612508508948270540907525581699760508529069416178410674258770255509026411673652685249) (2901042842726518726948452506515209863733569343867751889400310937792671747848711526478787413572905756801279498553654372801) := rfl
  have hBridge2 : q11EdgeS002G024082P01LogP4 = N3.frac (754639049139928460737160336958488030346420448284158933124267764232074349153196801) (2344462626824644017311364549759853584747073474458629759872647848901459300003169537110394430135041) := rfl
  have hBridge3 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt4 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge8 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge10 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge9.trans hBridge8
  have hInt11 : (2344462626824644017311364549759853584747073474458629759872647848901459300003169537110394430135041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2901042842726518726948452506515209863733569343867751889400310937792671747848711526478787413572905756801279498553654372801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (754639049139928460737160336958488030346420448284158933124267764232074349153196801 : Int) * (165742856164160442049 : Int) * (2901042842726518726948452506515209863733569343867751889400310937792671747848711526478787413572905756801279498553654372801 : Int) = (125076031377457966612508508948270540907525581699760508529069416178410674258770255509026411673652685249 : Int) * 2344462626824644017311364549759853584747073474458629759872647848901459300003169537110394430135041 * 1237402042384318450503361 := rfl
  have hBridge15 : (q11EdgeS002G024082P01LogP4 * (q11EdgeS002G024082P01LogY ^ 2)) = N3.frac (125076031377457966612508508948270540907525581699760508529069416178410674258770255509026411673652685249) (2901042842726518726948452506515209863733569343867751889400310937792671747848711526478787413572905756801279498553654372801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2901042842726518726948452506515209863733569343867751889400310937792671747848711526478787413572905756801279498553654372801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2901042842726518726948452506515209863733569343867751889400310937792671747848711526478787413572905756801279498553654372801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125076031377457966612508508948270540907525581699760508529069416178410674258770255509026411673652685249 : Int) * 2901042842726518726948452506515209863733569343867751889400310937792671747848711526478787413572905756801279498553654372801 = (125076031377457966612508508948270540907525581699760508529069416178410674258770255509026411673652685249 : Int) * 2901042842726518726948452506515209863733569343867751889400310937792671747848711526478787413572905756801279498553654372801 := rfl
  have hBridge19 : (q11EdgeS002G024082P01LogP4 * (q11EdgeS002G024082P01LogY ^ 2)) = q11EdgeS002G024082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P01LogY ^ 2) 4 q11EdgeS002G024082P01LogP4 q11EdgeS002G024082P01LogP5 q11EdgeS002G024082P01LogP4_exact hBridge19
theorem q11EdgeS002G024082P01LogP6_exact : (q11EdgeS002G024082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P01LogP6 := by
  have hBridge1 : q11EdgeS002G024082P01LogP6 = N3.frac (20730458678178034006967899770413995632400085873403378322228873937227460818988513732495641809717389255201409880971701635201) (3589756338634203410437776837696404679560500808437355501314867519477101381354660691384053307261348918683195653456444077016353199704068497197484161) := rfl
  have hBridge2 : q11EdgeS002G024082P01LogP5 = N3.frac (125076031377457966612508508948270540907525581699760508529069416178410674258770255509026411673652685249) (2901042842726518726948452506515209863733569343867751889400310937792671747848711526478787413572905756801279498553654372801) := rfl
  have hBridge3 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hInt4 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge8 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge10 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge9.trans hBridge8
  have hInt11 : (2901042842726518726948452506515209863733569343867751889400310937792671747848711526478787413572905756801279498553654372801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3589756338634203410437776837696404679560500808437355501314867519477101381354660691384053307261348918683195653456444077016353199704068497197484161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125076031377457966612508508948270540907525581699760508529069416178410674258770255509026411673652685249 : Int) * (165742856164160442049 : Int) * (3589756338634203410437776837696404679560500808437355501314867519477101381354660691384053307261348918683195653456444077016353199704068497197484161 : Int) = (20730458678178034006967899770413995632400085873403378322228873937227460818988513732495641809717389255201409880971701635201 : Int) * 2901042842726518726948452506515209863733569343867751889400310937792671747848711526478787413572905756801279498553654372801 * 1237402042384318450503361 := rfl
  have hBridge15 : (q11EdgeS002G024082P01LogP5 * (q11EdgeS002G024082P01LogY ^ 2)) = N3.frac (20730458678178034006967899770413995632400085873403378322228873937227460818988513732495641809717389255201409880971701635201) (3589756338634203410437776837696404679560500808437355501314867519477101381354660691384053307261348918683195653456444077016353199704068497197484161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3589756338634203410437776837696404679560500808437355501314867519477101381354660691384053307261348918683195653456444077016353199704068497197484161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3589756338634203410437776837696404679560500808437355501314867519477101381354660691384053307261348918683195653456444077016353199704068497197484161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20730458678178034006967899770413995632400085873403378322228873937227460818988513732495641809717389255201409880971701635201 : Int) * 3589756338634203410437776837696404679560500808437355501314867519477101381354660691384053307261348918683195653456444077016353199704068497197484161 = (20730458678178034006967899770413995632400085873403378322228873937227460818988513732495641809717389255201409880971701635201 : Int) * 3589756338634203410437776837696404679560500808437355501314867519477101381354660691384053307261348918683195653456444077016353199704068497197484161 := rfl
  have hBridge19 : (q11EdgeS002G024082P01LogP5 * (q11EdgeS002G024082P01LogY ^ 2)) = q11EdgeS002G024082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P01LogY ^ 2) 5 q11EdgeS002G024082P01LogP5 q11EdgeS002G024082P01LogP6 q11EdgeS002G024082P01LogP5_exact hBridge19
def q11EdgeS002G024082P01LogPositive : QI := ⟨((774849071081 : Rat) / 549755813888), ((387424535541 : Rat) / 274877906944)⟩
theorem q11EdgeS002G024082P01LogPositive_exact : logPos q11EdgeS002G024082P01LogArgument q11EdgeS002G024082P01LogK = q11EdgeS002G024082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082P01LogArgument q11EdgeS002G024082P01LogK q11EdgeS002G024082P01LogDown q11EdgeS002G024082P01LogUp q11EdgeS002G024082P01LogY q11EdgeS002G024082P01LogH0 q11EdgeS002G024082P01LogP6 q11EdgeS002G024082P01LogPositive
    q11EdgeS002G024082P01LogDown_exact q11EdgeS002G024082P01LogUp_exact q11EdgeS002G024082P01LogY_exact q11EdgeS002G024082P01LogH0_exact q11EdgeS002G024082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P01LogDown = N3.frac (562629929631) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G024082P01LogUp = N3.frac (1125259859263) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082P01LogY = N3.frac (12874115743) (1112385743519) := rfl
  have hBridge7 : q11EdgeS002G024082P01LogH0 = N3.frac (10052562293631333658159512136097667702742750463638415318962158237121754810598400296912614362395234524844451076171592085173868) (10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465) := rfl
  have hBridge8 : q11EdgeS002G024082P01LogP6 = N3.frac (20730458678178034006967899770413995632400085873403378322228873937227460818988513732495641809717389255201409880971701635201) (3589756338634203410437776837696404679560500808437355501314867519477101381354660691384053307261348918683195653456444077016353199704068497197484161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (562629929631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562629929630 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1112385743519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1112385743518 rfl
  have hInt15 : (0 : Int) * 1112385743519 ≤ (12874115743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12874115743 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G024082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12874115743 : Int) * (10052562293631333658159512136097667702742750463638415318962158237121754810598400296912614362395234524844451076171592085173868 : Int) * (11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335 : Int) = (129417850481927341286597155596534542357463088023047871717423087781786310614910848513098562858200395984477072225933985833111090911003924 : Int) * 1112385743519 * 10052113450047387388876387935075202177836817776501760296772077399451607606295785439248998388030118447316433462488412401755465 := rfl
  have hBridge21 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogH0) = N3.frac (129417850481927341286597155596534542357463088023047871717423087781786310614910848513098562858200395984477072225933985833111090911003924) (11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (129417850481927341286597155596534542357463088023047871717423087781786310614910848513098562858200395984477072225933985833111090911003924 : Int) * (11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335 : Int) = (258835700963854682573194311193069084714926176046095743434846175563572621229821697026197125716400791968954144451867971666222181822007848 : Int) * 1 * 11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogH0)) = N3.frac (258835700963854682573194311193069084714926176046095743434846175563572621229821697026197125716400791968954144451867971666222181822007848) (11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3589756338634203410437776837696404679560500808437355501314867519477101381354660691384053307261348918683195653456444077016353199704068497197484161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3993193773803651505684111912886311706666018633937588287864263887782518634193146196621212735377846578560293267381095606893679753174724926024328386210210902559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12874115743 : Int) * (20730458678178034006967899770413995632400085873403378322228873937227460818988513732495641809717389255201409880971701635201 : Int) * (3993193773803651505684111912886311706666018633937588287864263887782518634193146196621212735377846578560293267381095606893679753174724926024328386210210902559 : Int) = (266886324428342798165894810129932906798615186417334337847591672804422447101655697979693832901371651391247515584413540159240037069343 : Int) * 1112385743519 * 3589756338634203410437776837696404679560500808437355501314867519477101381354660691384053307261348918683195653456444077016353199704068497197484161 := rfl
  have hBridge31 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogP6) = N3.frac (266886324428342798165894810129932906798615186417334337847591672804422447101655697979693832901371651391247515584413540159240037069343) (3993193773803651505684111912886311706666018633937588287864263887782518634193146196621212735377846578560293267381095606893679753174724926024328386210210902559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1112385743519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (12874115743 : Int) * (12874115743 : Int) * (1237402042384318450503361 : Int) = (165742856164160442049 : Int) * 1112385743519 * 1112385743519 := rfl
  have hBridge36 : (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) = N3.frac (165742856164160442049) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G024082P01LogY ^ 2) = (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogY) := pow_two q11EdgeS002G024082P01LogY
  have hBridge38 : (q11EdgeS002G024082P01LogY ^ 2) = N3.frac (165742856164160442049) (1237402042384318450503361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1237402042384318450503361 - (165742856164160442049 : Int) * 1) * (1237402042384318450503361 : Int) = (1237236299528154290061312 : Int) * 1 * 1237402042384318450503361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G024082P01LogY ^ 2)) = N3.frac (1237236299528154290061312) (1237402042384318450503361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3993193773803651505684111912886311706666018633937588287864263887782518634193146196621212735377846578560293267381095606893679753174724926024328386210210902559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1237402042384318450503361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3992658908562915462791491630849067929242418863057580632894791519134223200462641103671756303902548657802003894740941646860277532237469898346959893438375395328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1237236299528154290061312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (266886324428342798165894810129932906798615186417334337847591672804422447101655697979693832901371651391247515584413540159240037069343 : Int) * 1237402042384318450503361 * (3992658908562915462791491630849067929242418863057580632894791519134223200462641103671756303902548657802003894740941646860277532237469898346959893438375395328 : Int) = (266886324428342798165894810129932906798615186417334337847591672804422447101655697979693832901371651391247515584413540159240037069343 : Int) * 3993193773803651505684111912886311706666018633937588287864263887782518634193146196621212735377846578560293267381095606893679753174724926024328386210210902559 * (1237236299528154290061312 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogP6) / ((1 : Rat) - (q11EdgeS002G024082P01LogY ^ 2))) = N3.frac (266886324428342798165894810129932906798615186417334337847591672804422447101655697979693832901371651391247515584413540159240037069343) (3992658908562915462791491630849067929242418863057580632894791519134223200462641103671756303902548657802003894740941646860277532237469898346959893438375395328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3992658908562915462791491630849067929242418863057580632894791519134223200462641103671756303902548657802003894740941646860277532237469898346959893438375395328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1996329454281457731395745815424533964621209431528790316447395759567111600231320551835878151951274328901001947370470823430138766118734949173479946719187697664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (266886324428342798165894810129932906798615186417334337847591672804422447101655697979693832901371651391247515584413540159240037069343 : Int) * (1996329454281457731395745815424533964621209431528790316447395759567111600231320551835878151951274328901001947370470823430138766118734949173479946719187697664 : Int) = (266886324428342798165894810129932906798615186417334337847591672804422447101655697979693832901371651391247515584413540159240037069343 : Int) * 1 * 3992658908562915462791491630849067929242418863057580632894791519134223200462641103671756303902548657802003894740941646860277532237469898346959893438375395328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogP6) / ((1 : Rat) - (q11EdgeS002G024082P01LogY ^ 2)))) = N3.frac (266886324428342798165894810129932906798615186417334337847591672804422447101655697979693832901371651391247515584413540159240037069343) (1996329454281457731395745815424533964621209431528790316447395759567111600231320551835878151951274328901001947370470823430138766118734949173479946719187697664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G024082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G024082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G024082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G024082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1125259859263 : Int) * 549755813888 - (562629929631 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G024082P01LogUp - q11EdgeS002G024082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1125259859262 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (562629929631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1125259859262 : Int) = (1 : Int) * 1099511627776 * (562629929631 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G024082P01LogUp - q11EdgeS002G024082P01LogDown) / q11EdgeS002G024082P01LogDown) = N3.frac (1) (1125259859262) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1996329454281457731395745815424533964621209431528790316447395759567111600231320551835878151951274328901001947370470823430138766118734949173479946719187697664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((258835700963854682573194311193069084714926176046095743434846175563572621229821697026197125716400791968954144451867971666222181822007848 : Int) * 1996329454281457731395745815424533964621209431528790316447395759567111600231320551835878151951274328901001947370470823430138766118734949173479946719187697664 - (266886324428342798165894810129932906798615186417334337847591672804422447101655697979693832901371651391247515584413540159240037069343 : Int) * 11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335) * (29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960 : Int) = (693162174991981571700787005846873275252302137283313613000044965014996801551133067951359465347506725548067855224682142766544888436427898536567368427017261103 : Int) * 11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335 * 1996329454281457731395745815424533964621209431528790316447395759567111600231320551835878151951274328901001947370470823430138766118734949173479946719187697664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogP6) / ((1 : Rat) - (q11EdgeS002G024082P01LogY ^ 2))))) = N3.frac (693162174991981571700787005846873275252302137283313613000044965014996801551133067951359465347506725548067855224682142766544888436427898536567368427017261103) (29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G024082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2855772191450296971410387728821564623767675540250001406355947150564830208155613734964196422507201665259840889983850703377922200372793601761073989943296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((693162174991981571700787005846873275252302137283313613000044965014996801551133067951359465347506725548067855224682142766544888436427898536567368427017261103 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960) * (2855772191450296971410387728821564623767675540250001406355947150564830208155613734964196422507201665259840889983850703377922200372793601761073989943296000000000000000000000 : Int) = (4025045981989954144970187704941014562974533459460859480175882311845545814395880699390291808698099618526432153432160088367770987833942689368805423959956485003226519296746239 : Int) * 29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogP6) / ((1 : Rat) - (q11EdgeS002G024082P01LogY ^ 2))))) + ((q11EdgeS002G024082P01LogK : Rat) * L2.lo)) = N3.frac (4025045981989954144970187704941014562974533459460859480175882311845545814395880699390291808698099618526432153432160088367770987833942689368805423959956485003226519296746239) (2855772191450296971410387728821564623767675540250001406355947150564830208155613734964196422507201665259840889983850703377922200372793601761073989943296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1996329454281457731395745815424533964621209431528790316447395759567111600231320551835878151951274328901001947370470823430138766118734949173479946719187697664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((258835700963854682573194311193069084714926176046095743434846175563572621229821697026197125716400791968954144451867971666222181822007848 : Int) * 1996329454281457731395745815424533964621209431528790316447395759567111600231320551835878151951274328901001947370470823430138766118734949173479946719187697664 + (266886324428342798165894810129932906798615186417334337847591672804422447101655697979693832901371651391247515584413540159240037069343 : Int) * 11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335) * (29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960 : Int) = (693162174991981571700795012436606125536247114127617510987248923470589321581268495701543598020919775219007246039669183916086625861895430942772145628129341393 : Int) * 11181827694068303286358684783141709873772256605366826994537121413667192489989173111275091076844915778783728667437464225448653474846581335 * 1996329454281457731395745815424533964621209431528790316447395759567111600231320551835878151951274328901001947370470823430138766118734949173479946719187697664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogP6) / ((1 : Rat) - (q11EdgeS002G024082P01LogY ^ 2))))) = N3.frac (693162174991981571700795012436606125536247114127617510987248923470589321581268495701543598020919775219007246039669183916086625861895430942772145628129341393) (29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1125259859262 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((693162174991981571700795012436606125536247114127617510987248923470589321581268495701543598020919775219007246039669183916086625861895430942772145628129341393 : Int) * 1125259859262 + (1 : Int) * 29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960) * (29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960 : Int) = (693162175018593150855374658943339215929551492886473063692174568505991244146633346498504460168526540952393406321574214722573382695680747016442975315390443473 : Int) * 29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960 * 1125259859262 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogP6) / ((1 : Rat) - (q11EdgeS002G024082P01LogY ^ 2))))) + ((q11EdgeS002G024082P01LogUp - q11EdgeS002G024082P01LogDown) / q11EdgeS002G024082P01LogDown)) = N3.frac (693162175018593150855374658943339215929551492886473063692174568505991244146633346498504460168526540952393406321574214722573382695680747016442975315390443473) (29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G024082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2855772191450296971410387728821564623767675540250001406355947150564830208155613734964196422507201665259840889983850703377922200372793601761073989943296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((693162175018593150855374658943339215929551492886473063692174568505991244146633346498504460168526540952393406321574214722573382695680747016442975315390443473 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960) * (2855772191450296971410387728821564623767675540250001406355947150564830208155613734964196422507201665259840889983850703377922200372793601761073989943296000000000000000000000 : Int) = (4025045981992492022931773468559952024123665399355144250152571258229676116070620742203989465599264572898781119616340376856450735671044337049353116246632437041534128702414081 : Int) * 29944941814221865970936187231368009469318141472931854746710936393506674003469808277538172279269114933515029210557062351452081491781024237602199200787815464960 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogP6) / ((1 : Rat) - (q11EdgeS002G024082P01LogY ^ 2))))) + ((q11EdgeS002G024082P01LogUp - q11EdgeS002G024082P01LogDown) / q11EdgeS002G024082P01LogDown)) + ((q11EdgeS002G024082P01LogK : Rat) * L2.hi)) = N3.frac (4025045981992492022931773468559952024123665399355144250152571258229676116070620742203989465599264572898781119616340376856450735671044337049353116246632437041534128702414081) (2855772191450296971410387728821564623767675540250001406355947150564830208155613734964196422507201665259840889983850703377922200372793601761073989943296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2855772191450296971410387728821564623767675540250001406355947150564830208155613734964196422507201665259840889983850703377922200372793601761073989943296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1549698142162 : Int) * 2855772191450296971410387728821564623767675540250001406355947150564830208155613734964196422507201665259840889983850703377922200372793601761073989943296000000000000000000000 ≤ (4025045981989954144970187704941014562974533459460859480175882311845545814395880699390291808698099618526432153432160088367770987833942689368805423959956485003226519296746239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2594264657916274229095161146261251011349281960487045764127062565868016190816019766629484205154019306125254741524910084592470312773528069883063741178970844016132023295934464 rfl
  have hInt114 : (4025045981989954144970187704941014562974533459460859480175882311845545814395880699390291808698099618526432153432160088367770987833942689368805423959956485003226519296746239 : Int) * 1099511627776 < ((1549698142162 : Int)+1) * 2855772191450296971410387728821564623767675540250001406355947150564830208155613734964196422507201665259840889983850703377922200372793601761073989943296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261507533534022742315226582560313612418393579762955642228884584696814017339593968334712217353182359134586148458940618785451887599265531878010248764325155983867976704065535 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogP6) / ((1 : Rat) - (q11EdgeS002G024082P01LogY ^ 2))))) + ((q11EdgeS002G024082P01LogK : Rat) * L2.lo))) = N3.frac (1549698142162) 1099511627776 := root129_rdn_cert (1549698142162 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2855772191450296971410387728821564623767675540250001406355947150564830208155613734964196422507201665259840889983850703377922200372793601761073989943296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1549698142164 : Int)-1) * 2855772191450296971410387728821564623767675540250001406355947150564830208155613734964196422507201665259840889983850703377922200372793601761073989943296000000000000000000000 < (4025045981992492022931773468559952024123665399355144250152571258229676116070620742203989465599264572898781119616340376856450735671044337049353116246632437041534128702414081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2528918795105977012570661905066505110139247216592041371412612783782549358397047880582326715272997854744262267982603874751396039611382465445425413109779569849188901093113855 rfl
  have hInt118 : (4025045981992492022931773468559952024123665399355144250152571258229676116070620742203989465599264572898781119616340376856450735671044337049353116246632437041534128702414081 : Int) * 1099511627776 ≤ (1549698142164 : Int) * 2855772191450296971410387728821564623767675540250001406355947150564830208155613734964196422507201665259840889983850703377922200372793601761073989943296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326853396344319958839725823755059513628428323657960034943334366782280849758565854381869707234203810515578622001246828626526160761411136315648576833516430150811098906886144 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogP6) / ((1 : Rat) - (q11EdgeS002G024082P01LogY ^ 2))))) + ((q11EdgeS002G024082P01LogUp - q11EdgeS002G024082P01LogDown) / q11EdgeS002G024082P01LogDown)) + ((q11EdgeS002G024082P01LogK : Rat) * L2.hi))) = N3.frac (1549698142164) 1099511627776 := root129_rup_cert (1549698142164 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G024082P01LogPositive.lo = N3.frac (774849071081) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G024082P01LogPositive.hi = N3.frac (387424535541) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1549698142162 : Int) * 549755813888 = (774849071081 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogP6) / ((1 : Rat) - (q11EdgeS002G024082P01LogY ^ 2))))) + ((q11EdgeS002G024082P01LogK : Rat) * L2.lo))) = q11EdgeS002G024082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1549698142164 : Int) * 274877906944 = (387424535541 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P01LogY * q11EdgeS002G024082P01LogP6) / ((1 : Rat) - (q11EdgeS002G024082P01LogY ^ 2))))) + ((q11EdgeS002G024082P01LogUp - q11EdgeS002G024082P01LogDown) / q11EdgeS002G024082P01LogDown)) + ((q11EdgeS002G024082P01LogK : Rat) * L2.hi))) = q11EdgeS002G024082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G024082P01LogValue : QI := ⟨((774849071081 : Rat) / 549755813888), ((387424535541 : Rat) / 274877906944)⟩
theorem q11EdgeS002G024082P01LogValue_exact : logI q11EdgeS002G024082P01LogArgument = q11EdgeS002G024082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082P01LogArgument q11EdgeS002G024082P01LogK q11EdgeS002G024082P01LogPositive q11EdgeS002G024082P01LogValue q11EdgeS002G024082P01LogK_exact q11EdgeS002G024082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P01LogArgument = N3.frac (2591665202497345531389069934218053717569) (633090659457809381620007139840006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (633090659457809381620007139840006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633090659457809381620007139840006249999 rfl
  have hInt7 : (0 : Int) * 633090659457809381620007139840006250000 < (2591665202497345531389069934218053717569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2591665202497345531389069934218053717568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P01LogPositive.lo = N3.frac (774849071081) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G024082P01LogPositive.hi = N3.frac (387424535541) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G024082P01LogValue.lo = N3.frac (774849071081) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G024082P01LogValue.hi = N3.frac (387424535541) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (774849071081 : Int) * 549755813888 = (774849071081 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G024082P01LogPositive.lo = q11EdgeS002G024082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (387424535541 : Int) * 274877906944 = (387424535541 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G024082P01LogPositive.hi = q11EdgeS002G024082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082P01AtanMagnitude : Rat := ((50700288978749053663 : Rat) / 4598467132500000000)
def q11EdgeS002G024082P01AtanReduced : Rat := ((4598467132500000000 : Rat) / 50700288978749053663)
def q11EdgeS002G024082P01AtanRatio : Rat := ((4598467132500000000 : Rat) / 50700288978749053663)
def q11EdgeS002G024082P01AtanDown : Rat := ((12465580039 : Rat) / 137438953472)
def q11EdgeS002G024082P01AtanUp : Rat := ((99724640313 : Rat) / 1099511627776)
def q11EdgeS002G024082P01AtanIndex : Nat := 0
theorem q11EdgeS002G024082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082P01AtanArgument = q11EdgeS002G024082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082P01AtanArgument = N3.frac (50700288978749053663) (4598467132500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4598467132500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4598467132499999999 rfl
  have hInt5 : (0 : Int) * 4598467132500000000 ≤ (50700288978749053663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50700288978749053663 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082P01AtanMagnitude = N3.frac (50700288978749053663) (4598467132500000000) := rfl
  have hInt8 : (4598467132500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4598467132500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50700288978749053663 : Int) * 4598467132500000000 = (50700288978749053663 : Int) * 4598467132500000000 := rfl
  have hBridge11 : q11EdgeS002G024082P01AtanArgument = q11EdgeS002G024082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082P01AtanMagnitude = q11EdgeS002G024082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G024082P01AtanMagnitude = N3.frac (50700288978749053663) (4598467132500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4598467132500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4598467132499999999 rfl
  have hInt5 : (1 : Int) * 4598467132500000000 < (50700288978749053663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46101821846249053662 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4598467132500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50700288978749053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50700288978749053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4598467132500000000 * (50700288978749053663 : Int) = (4598467132500000000 : Int) * 1 * (50700288978749053663 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082P01AtanMagnitude) = N3.frac (4598467132500000000) (50700288978749053663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082P01AtanReduced = N3.frac (4598467132500000000) (50700288978749053663) := rfl
  have hInt14 : (50700288978749053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (50700288978749053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4598467132500000000 : Int) * 50700288978749053663 = (4598467132500000000 : Int) * 50700288978749053663 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082P01AtanMagnitude) = q11EdgeS002G024082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082P01AtanIndex_exact : atIdx q11EdgeS002G024082P01AtanReduced = q11EdgeS002G024082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G024082P01AtanReduced = N3.frac (4598467132500000000) (50700288978749053663) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (50700288978749053663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50700288978749053662 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4598467132500000000 : Int) * 8 < (1 : Int) * 50700288978749053663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13912551918749053662 rfl
  have hBridge13 : q11EdgeS002G024082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G024082P01AtanIndex]
theorem q11EdgeS002G024082P01AtanRatio_exact : (q11EdgeS002G024082P01AtanReduced - (q11EdgeS002G024082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082P01AtanReduced * ((q11EdgeS002G024082P01AtanIndex : Rat) / 4)) = q11EdgeS002G024082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G024082P01AtanReduced = N3.frac (4598467132500000000) (50700288978749053663) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G024082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G024082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G024082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (50700288978749053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50700288978749053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4598467132500000000 : Int) * 1 - (0 : Int) * 50700288978749053663) * (50700288978749053663 : Int) = (4598467132500000000 : Int) * 50700288978749053663 * 1 := rfl
  have hBridge16 : (q11EdgeS002G024082P01AtanReduced - ((q11EdgeS002G024082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4598467132500000000) (50700288978749053663) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (50700288978749053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4598467132500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 50700288978749053663 * 1 := rfl
  have hBridge22 : (q11EdgeS002G024082P01AtanReduced * ((q11EdgeS002G024082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082P01AtanReduced * ((q11EdgeS002G024082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (50700288978749053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50700288978749053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4598467132500000000 : Int) * 1 * (50700288978749053663 : Int) = (4598467132500000000 : Int) * 50700288978749053663 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P01AtanReduced - ((q11EdgeS002G024082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P01AtanReduced * ((q11EdgeS002G024082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4598467132500000000) (50700288978749053663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082P01AtanRatio = N3.frac (4598467132500000000) (50700288978749053663) := rfl
  have hInt35 : (50700288978749053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50700288978749053663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4598467132500000000 : Int) * 50700288978749053663 = (4598467132500000000 : Int) * 50700288978749053663 := rfl
  have hBridge38 : ((q11EdgeS002G024082P01AtanReduced - ((q11EdgeS002G024082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P01AtanReduced * ((q11EdgeS002G024082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082P01AtanDown_exact : rdn q11EdgeS002G024082P01AtanRatio = q11EdgeS002G024082P01AtanDown := by
  have hBridge1 : q11EdgeS002G024082P01AtanRatio = N3.frac (4598467132500000000) (50700288978749053663) := rfl
  have hInt2 : 0 < (50700288978749053663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99724640312 : Int) * 50700288978749053663 ≤ (4598467132500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9302884066938937144 rfl
  have hInt4 : (4598467132500000000 : Int) * 1099511627776 < ((99724640312 : Int)+1) * 50700288978749053663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41397404911810116518 rfl
  have hBridge5 : (rdn q11EdgeS002G024082P01AtanRatio) = N3.frac (99724640312) 1099511627776 := root129_rdn_cert (99724640312 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99724640312 : Int) * 137438953472 = (12465580039 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082P01AtanRatio) = q11EdgeS002G024082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082P01AtanUp_exact : rup q11EdgeS002G024082P01AtanRatio = q11EdgeS002G024082P01AtanUp := by
  have hBridge1 : q11EdgeS002G024082P01AtanRatio = N3.frac (4598467132500000000) (50700288978749053663) := rfl
  have hInt2 : 0 < (50700288978749053663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99724640313 : Int)-1) * 50700288978749053663 < (4598467132500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9302884066938937143 rfl
  have hInt4 : (4598467132500000000 : Int) * 1099511627776 ≤ (99724640313 : Int) * 50700288978749053663 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41397404911810116519 rfl
  have hBridge5 : (rup q11EdgeS002G024082P01AtanRatio) = N3.frac (99724640313) 1099511627776 := root129_rup_cert (99724640313 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P01AtanUp = N3.frac (99724640313) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99724640313 : Int) * 1099511627776 = (99724640313 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082P01AtanRatio) = q11EdgeS002G024082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082P01AtanH0 : Rat := ((755478818365725848899939085921322015648471769668684931958952198564293048640997416212643983970787268995954973731967 : Rat) / (315 * 2 ^ 370))
def q11EdgeS002G024082P01AtanH1 : Rat := ((13302451973708376565323334146654882875539750376997207810249052426488819264618523741474788433 : Rat) / (315 * 2 ^ 296))
def q11EdgeS002G024082P01AtanH2 : Rat := ((422139980189361658311546027012989142580151223657043888929466549322207 : Rat) / (315 * 2 ^ 222))
def q11EdgeS002G024082P01AtanH3 : Rat := ((3190898871388236859802062902683223769800518909 : Rat) / (63 * 2 ^ 148))
def q11EdgeS002G024082P01AtanH4 : Rat := ((18762328097716904748085 : Rat) / (9 * 2 ^ 74))
def q11EdgeS002G024082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P01AtanP1 : Rat := ((155390685708715241521 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G024082P01AtanP2 : Rat := ((24146265205024719202054557334169362393441 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G024082P01AtanP3 : Rat := ((3752104707513282735349123523587653128834618071671112941263761 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G024082P01AtanP4 : Rat := ((583042123351387444841931255578412679507090681485951010585524683712900064079820481 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G024082P01AtanP5 : Rat := ((90599315344637430022282641448835992946625804063895284972691185322050038138002303157285833814237391601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G024082P01AtanP6 : Rat := ((14078289736143336983914022488762796042768998237650231289331059786129256325404765365009871867760601595981758321931771865121 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G024082P01AtanH6_exact : hsum (-q11EdgeS002G024082P01AtanDown ^ 2) 6 0 = q11EdgeS002G024082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12465580039 : Int) * (12465580039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01AtanDown ^ 2) = (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) := pow_two q11EdgeS002G024082P01AtanDown
  have hBridge8 : (q11EdgeS002G024082P01AtanDown ^ 2) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P01AtanDown ^ 2)) = N3.frac (-155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082P01AtanH5_exact : hsum (-q11EdgeS002G024082P01AtanDown ^ 2) 5 1 = q11EdgeS002G024082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12465580039 : Int) * (12465580039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01AtanDown ^ 2) = (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) := pow_two q11EdgeS002G024082P01AtanDown
  have hBridge8 : (q11EdgeS002G024082P01AtanDown ^ 2) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P01AtanDown ^ 2)) = N3.frac (-155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-155390685708715241521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH6)) = q11EdgeS002G024082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P01AtanDown ^ 2) 5 0 q11EdgeS002G024082P01AtanH6 q11EdgeS002G024082P01AtanH5 q11EdgeS002G024082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5ffc640141dc146f : q11EdgeS002G024082P01AtanH4 = N3.frac (18762328097716904748085) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanH4_exact : hsum (-q11EdgeS002G024082P01AtanDown ^ 2) 4 2 = q11EdgeS002G024082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12465580039 : Int) * (12465580039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01AtanDown ^ 2) = (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) := pow_two q11EdgeS002G024082P01AtanDown
  have hBridge8 : (q11EdgeS002G024082P01AtanDown ^ 2) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P01AtanDown ^ 2)) = N3.frac (-155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P01AtanH4 = N3.frac (18762328097716904748085) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5ffc640141dc146f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-155390685708715241521 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-14126425973519567411 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH5) = N3.frac (-14126425973519567411) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-14126425973519567411 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18762328097716904748085 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH5)) = N3.frac (18762328097716904748085) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18762328097716904748085 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18762328097716904748085 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH5)) = q11EdgeS002G024082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P01AtanDown ^ 2) 4 1 q11EdgeS002G024082P01AtanH5 q11EdgeS002G024082P01AtanH4 q11EdgeS002G024082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2c8911288afeb291 : q11EdgeS002G024082P01AtanH3 = N3.frac (3190898871388236859802062902683223769800518909) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanH3_exact : hsum (-q11EdgeS002G024082P01AtanDown ^ 2) 3 3 = q11EdgeS002G024082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12465580039 : Int) * (12465580039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01AtanDown ^ 2) = (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) := pow_two q11EdgeS002G024082P01AtanDown
  have hBridge8 : (q11EdgeS002G024082P01AtanDown ^ 2) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P01AtanDown ^ 2)) = N3.frac (-155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P01AtanH3 = N3.frac (3190898871388236859802062902683223769800518909) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2c8911288afeb291
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P01AtanH4 = N3.frac (18762328097716904748085) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5ffc640141dc146f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-155390685708715241521 : Int) * (18762328097716904748085 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-2915491028596124654154361225448612437237285 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH4) = N3.frac (-2915491028596124654154361225448612437237285) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-2915491028596124654154361225448612437237285 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3190898871388236859802062902683223769800518909 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH4)) = N3.frac (3190898871388236859802062902683223769800518909) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3190898871388236859802062902683223769800518909 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3190898871388236859802062902683223769800518909 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH4)) = q11EdgeS002G024082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P01AtanDown ^ 2) 3 2 q11EdgeS002G024082P01AtanH4 q11EdgeS002G024082P01AtanH3 q11EdgeS002G024082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1690a7cd0c22a961 : q11EdgeS002G024082P01AtanH2 = N3.frac (422139980189361658311546027012989142580151223657043888929466549322207) (((315 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanH2_exact : hsum (-q11EdgeS002G024082P01AtanDown ^ 2) 2 4 = q11EdgeS002G024082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12465580039 : Int) * (12465580039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01AtanDown ^ 2) = (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) := pow_two q11EdgeS002G024082P01AtanDown
  have hBridge8 : (q11EdgeS002G024082P01AtanDown ^ 2) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P01AtanDown ^ 2)) = N3.frac (-155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P01AtanH2 = N3.frac (422139980189361658311546027012989142580151223657043888929466549322207) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1690a7cd0c22a961
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P01AtanH3 = N3.frac (3190898871388236859802062902683223769800518909) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2c8911288afeb291
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-155390685708715241521 : Int) * (3190898871388236859802062902683223769800518909 : Int) * (((63 * 2 ^ 222 : Nat) : Int) : Int) = (-495835963652183690891892121514008105926760199594025529583062420589 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH3) = N3.frac (-495835963652183690891892121514008105926760199594025529583062420589) (((63 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 222 : Nat) : Int) + (-495835963652183690891892121514008105926760199594025529583062420589 : Int) * 5) * (((315 * 2 ^ 222 : Nat) : Int) : Int) = (422139980189361658311546027012989142580151223657043888929466549322207 : Int) * 5 * ((63 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH3)) = N3.frac (422139980189361658311546027012989142580151223657043888929466549322207) (((315 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (422139980189361658311546027012989142580151223657043888929466549322207 : Int) * ((315 * 2 ^ 222 : Nat) : Int) = (422139980189361658311546027012989142580151223657043888929466549322207 : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH3)) = q11EdgeS002G024082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P01AtanDown ^ 2) 2 3 q11EdgeS002G024082P01AtanH3 q11EdgeS002G024082P01AtanH2 q11EdgeS002G024082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9fea2a83d5a8198a : q11EdgeS002G024082P01AtanH1 = N3.frac (13302451973708376565323334146654882875539750376997207810249052426488819264618523741474788433) (((315 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanH1_exact : hsum (-q11EdgeS002G024082P01AtanDown ^ 2) 1 5 = q11EdgeS002G024082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12465580039 : Int) * (12465580039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01AtanDown ^ 2) = (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) := pow_two q11EdgeS002G024082P01AtanDown
  have hBridge8 : (q11EdgeS002G024082P01AtanDown ^ 2) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P01AtanDown ^ 2)) = N3.frac (-155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P01AtanH1 = N3.frac (13302451973708376565323334146654882875539750376997207810249052426488819264618523741474788433) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9fea2a83d5a8198a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P01AtanH2 = N3.frac (422139980189361658311546027012989142580151223657043888929466549322207) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1690a7cd0c22a961
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-155390685708715241521 : Int) * (422139980189361658311546027012989142580151223657043888929466549322207 : Int) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (-65596620986688375813340683531661306360510956435498834550619272399308015078373392853756847 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH2) = N3.frac (-65596620986688375813340683531661306360510956435498834550619272399308015078373392853756847) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 296 : Nat) : Int) + (-65596620986688375813340683531661306360510956435498834550619272399308015078373392853756847 : Int) * 3) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (13302451973708376565323334146654882875539750376997207810249052426488819264618523741474788433 : Int) * 3 * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH2)) = N3.frac (13302451973708376565323334146654882875539750376997207810249052426488819264618523741474788433) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (13302451973708376565323334146654882875539750376997207810249052426488819264618523741474788433 : Int) * ((315 * 2 ^ 296 : Nat) : Int) = (13302451973708376565323334146654882875539750376997207810249052426488819264618523741474788433 : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH2)) = q11EdgeS002G024082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P01AtanDown ^ 2) 1 4 q11EdgeS002G024082P01AtanH2 q11EdgeS002G024082P01AtanH1 q11EdgeS002G024082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_880ba71638261565 : q11EdgeS002G024082P01AtanH0 = N3.frac (755478818365725848899939085921322015648471769668684931958952198564293048640997416212643983970787268995954973731967) (((315 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanH0_exact : hsum (-q11EdgeS002G024082P01AtanDown ^ 2) 0 6 = q11EdgeS002G024082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12465580039 : Int) * (12465580039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P01AtanDown ^ 2) = (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) := pow_two q11EdgeS002G024082P01AtanDown
  have hBridge8 : (q11EdgeS002G024082P01AtanDown ^ 2) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P01AtanDown ^ 2)) = N3.frac (-155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P01AtanH0 = N3.frac (755478818365725848899939085921322015648471769668684931958952198564293048640997416212643983970787268995954973731967) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_880ba71638261565
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P01AtanH1 = N3.frac (13302451973708376565323334146654882875539750376997207810249052426488819264618523741474788433) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9fea2a83d5a8198a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-155390685708715241521 : Int) * (13302451973708376565323334146654882875539750376997207810249052426488819264618523741474788433 : Int) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (-2067077133801797088091775379046535901828393307182725536391577213136294499970683311006764948203723854025972126593 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH1) = N3.frac (-2067077133801797088091775379046535901828393307182725536391577213136294499970683311006764948203723854025972126593) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 370 : Nat) : Int) + (-2067077133801797088091775379046535901828393307182725536391577213136294499970683311006764948203723854025972126593 : Int) * 1) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (755478818365725848899939085921322015648471769668684931958952198564293048640997416212643983970787268995954973731967 : Int) * 1 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH1)) = N3.frac (755478818365725848899939085921322015648471769668684931958952198564293048640997416212643983970787268995954973731967) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (755478818365725848899939085921322015648471769668684931958952198564293048640997416212643983970787268995954973731967 : Int) * ((315 * 2 ^ 370 : Nat) : Int) = (755478818365725848899939085921322015648471769668684931958952198564293048640997416212643983970787268995954973731967 : Int) * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P01AtanDown ^ 2)) * q11EdgeS002G024082P01AtanH1)) = q11EdgeS002G024082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P01AtanDown ^ 2) 0 5 q11EdgeS002G024082P01AtanH1 q11EdgeS002G024082P01AtanH0 q11EdgeS002G024082P01AtanH1_exact hBridge33
theorem q11EdgeS002G024082P01AtanP0_exact : (q11EdgeS002G024082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G024082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_95425f83d5ab82bc : q11EdgeS002G024082P01AtanP1 = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanP1_exact : (q11EdgeS002G024082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G024082P01AtanP1 = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_95425f83d5ab82bc
  have hBridge2 : q11EdgeS002G024082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12465580039 : Int) * (12465580039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P01AtanDown ^ 2) = (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) := pow_two q11EdgeS002G024082P01AtanDown
  have hBridge10 : (q11EdgeS002G024082P01AtanDown ^ 2) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (155390685708715241521 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P01AtanP0 * (q11EdgeS002G024082P01AtanDown ^ 2)) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155390685708715241521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (155390685708715241521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P01AtanP0 * (q11EdgeS002G024082P01AtanDown ^ 2)) = q11EdgeS002G024082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P01AtanDown ^ 2) 0 q11EdgeS002G024082P01AtanP0 q11EdgeS002G024082P01AtanP1 q11EdgeS002G024082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0e3bb4250ed73de0 : q11EdgeS002G024082P01AtanP2 = N3.frac (24146265205024719202054557334169362393441) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanP2_exact : (q11EdgeS002G024082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G024082P01AtanP2 = N3.frac (24146265205024719202054557334169362393441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0e3bb4250ed73de0
  have hBridge2 : q11EdgeS002G024082P01AtanP1 = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_95425f83d5ab82bc
  have hBridge3 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12465580039 : Int) * (12465580039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P01AtanDown ^ 2) = (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) := pow_two q11EdgeS002G024082P01AtanDown
  have hBridge10 : (q11EdgeS002G024082P01AtanDown ^ 2) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155390685708715241521 : Int) * (155390685708715241521 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (24146265205024719202054557334169362393441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P01AtanP1 * (q11EdgeS002G024082P01AtanDown ^ 2)) = N3.frac (24146265205024719202054557334169362393441) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24146265205024719202054557334169362393441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (24146265205024719202054557334169362393441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P01AtanP1 * (q11EdgeS002G024082P01AtanDown ^ 2)) = q11EdgeS002G024082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P01AtanDown ^ 2) 1 q11EdgeS002G024082P01AtanP1 q11EdgeS002G024082P01AtanP2 q11EdgeS002G024082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_771850871f9d6893 : q11EdgeS002G024082P01AtanP3 = N3.frac (3752104707513282735349123523587653128834618071671112941263761) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanP3_exact : (q11EdgeS002G024082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G024082P01AtanP3 = N3.frac (3752104707513282735349123523587653128834618071671112941263761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_771850871f9d6893
  have hBridge2 : q11EdgeS002G024082P01AtanP2 = N3.frac (24146265205024719202054557334169362393441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0e3bb4250ed73de0
  have hBridge3 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12465580039 : Int) * (12465580039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P01AtanDown ^ 2) = (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) := pow_two q11EdgeS002G024082P01AtanDown
  have hBridge10 : (q11EdgeS002G024082P01AtanDown ^ 2) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24146265205024719202054557334169362393441 : Int) * (155390685708715241521 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3752104707513282735349123523587653128834618071671112941263761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P01AtanP2 * (q11EdgeS002G024082P01AtanDown ^ 2)) = N3.frac (3752104707513282735349123523587653128834618071671112941263761) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3752104707513282735349123523587653128834618071671112941263761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3752104707513282735349123523587653128834618071671112941263761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P01AtanP2 * (q11EdgeS002G024082P01AtanDown ^ 2)) = q11EdgeS002G024082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P01AtanDown ^ 2) 2 q11EdgeS002G024082P01AtanP2 q11EdgeS002G024082P01AtanP3 q11EdgeS002G024082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5a1b6dff26413469 : q11EdgeS002G024082P01AtanP4 = N3.frac (583042123351387444841931255578412679507090681485951010585524683712900064079820481) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanP4_exact : (q11EdgeS002G024082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G024082P01AtanP4 = N3.frac (583042123351387444841931255578412679507090681485951010585524683712900064079820481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5a1b6dff26413469
  have hBridge2 : q11EdgeS002G024082P01AtanP3 = N3.frac (3752104707513282735349123523587653128834618071671112941263761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_771850871f9d6893
  have hBridge3 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12465580039 : Int) * (12465580039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P01AtanDown ^ 2) = (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) := pow_two q11EdgeS002G024082P01AtanDown
  have hBridge10 : (q11EdgeS002G024082P01AtanDown ^ 2) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3752104707513282735349123523587653128834618071671112941263761 : Int) * (155390685708715241521 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (583042123351387444841931255578412679507090681485951010585524683712900064079820481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P01AtanP3 * (q11EdgeS002G024082P01AtanDown ^ 2)) = N3.frac (583042123351387444841931255578412679507090681485951010585524683712900064079820481) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (583042123351387444841931255578412679507090681485951010585524683712900064079820481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (583042123351387444841931255578412679507090681485951010585524683712900064079820481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P01AtanP3 * (q11EdgeS002G024082P01AtanDown ^ 2)) = q11EdgeS002G024082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P01AtanDown ^ 2) 3 q11EdgeS002G024082P01AtanP3 q11EdgeS002G024082P01AtanP4 q11EdgeS002G024082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e4f37c6f898f5519 : q11EdgeS002G024082P01AtanP5 = N3.frac (90599315344637430022282641448835992946625804063895284972691185322050038138002303157285833814237391601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanP5_exact : (q11EdgeS002G024082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G024082P01AtanP5 = N3.frac (90599315344637430022282641448835992946625804063895284972691185322050038138002303157285833814237391601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e4f37c6f898f5519
  have hBridge2 : q11EdgeS002G024082P01AtanP4 = N3.frac (583042123351387444841931255578412679507090681485951010585524683712900064079820481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5a1b6dff26413469
  have hBridge3 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12465580039 : Int) * (12465580039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P01AtanDown ^ 2) = (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) := pow_two q11EdgeS002G024082P01AtanDown
  have hBridge10 : (q11EdgeS002G024082P01AtanDown ^ 2) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (583042123351387444841931255578412679507090681485951010585524683712900064079820481 : Int) * (155390685708715241521 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (90599315344637430022282641448835992946625804063895284972691185322050038138002303157285833814237391601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P01AtanP4 * (q11EdgeS002G024082P01AtanDown ^ 2)) = N3.frac (90599315344637430022282641448835992946625804063895284972691185322050038138002303157285833814237391601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90599315344637430022282641448835992946625804063895284972691185322050038138002303157285833814237391601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (90599315344637430022282641448835992946625804063895284972691185322050038138002303157285833814237391601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P01AtanP4 * (q11EdgeS002G024082P01AtanDown ^ 2)) = q11EdgeS002G024082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P01AtanDown ^ 2) 4 q11EdgeS002G024082P01AtanP4 q11EdgeS002G024082P01AtanP5 q11EdgeS002G024082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b2024515da6979b8 : q11EdgeS002G024082P01AtanP6 = N3.frac (14078289736143336983914022488762796042768998237650231289331059786129256325404765365009871867760601595981758321931771865121) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanP6_exact : (q11EdgeS002G024082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G024082P01AtanP6 = N3.frac (14078289736143336983914022488762796042768998237650231289331059786129256325404765365009871867760601595981758321931771865121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b2024515da6979b8
  have hBridge2 : q11EdgeS002G024082P01AtanP5 = N3.frac (90599315344637430022282641448835992946625804063895284972691185322050038138002303157285833814237391601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e4f37c6f898f5519
  have hBridge3 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12465580039 : Int) * (12465580039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (155390685708715241521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P01AtanDown ^ 2) = (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanDown) := pow_two q11EdgeS002G024082P01AtanDown
  have hBridge10 : (q11EdgeS002G024082P01AtanDown ^ 2) = N3.frac (155390685708715241521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90599315344637430022282641448835992946625804063895284972691185322050038138002303157285833814237391601 : Int) * (155390685708715241521 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (14078289736143336983914022488762796042768998237650231289331059786129256325404765365009871867760601595981758321931771865121 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P01AtanP5 * (q11EdgeS002G024082P01AtanDown ^ 2)) = N3.frac (14078289736143336983914022488762796042768998237650231289331059786129256325404765365009871867760601595981758321931771865121) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14078289736143336983914022488762796042768998237650231289331059786129256325404765365009871867760601595981758321931771865121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (14078289736143336983914022488762796042768998237650231289331059786129256325404765365009871867760601595981758321931771865121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P01AtanP5 * (q11EdgeS002G024082P01AtanDown ^ 2)) = q11EdgeS002G024082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P01AtanDown ^ 2) 5 q11EdgeS002G024082P01AtanP5 q11EdgeS002G024082P01AtanP6 q11EdgeS002G024082P01AtanP5_exact hBridge19
def q11EdgeS002G024082P01AtanSeries : QI := ⟨((2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411 : Rat) / (4095 * 2 ^ 481)), ((2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821 : Rat) / (4095 * 2 ^ 481))⟩
def q11EdgeS002G024082P01AtanShifted : QI := ⟨((2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411 : Rat) / (4095 * 2 ^ 481)), ((2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821 : Rat) / (4095 * 2 ^ 481))⟩
def q11EdgeS002G024082P01AtanPositive : QI := ⟨((721896239787720824810246698142845222515464299885624858247262319482038201882649999102769578039659852324770112065198597267768116525750796980670132690440489364961399 : Rat) / (78105926513671875 * 2 ^ 481)), ((721896239788166452444823455272284500745559689086781106047527480002719381644719270757010860785265724357547758537907419891119353981357011653283247295658744508761993 : Rat) / (78105926513671875 * 2 ^ 481))⟩
def q11EdgeS002G024082P01AtanValue : QI := ⟨((1627656299443 : Rat) / 1099511627776), ((1627656299445 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f669657c55220b39 : q11EdgeS002G024082P01AtanSeries.lo = N3.frac (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23b959466a0d7d75 : q11EdgeS002G024082P01AtanSeries.hi = N3.frac (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanSeries_exact : atser q11EdgeS002G024082P01AtanRatio = q11EdgeS002G024082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082P01AtanRatio q11EdgeS002G024082P01AtanDown q11EdgeS002G024082P01AtanUp q11EdgeS002G024082P01AtanH0 q11EdgeS002G024082P01AtanP6 q11EdgeS002G024082P01AtanSeries
    q11EdgeS002G024082P01AtanDown_exact q11EdgeS002G024082P01AtanUp_exact q11EdgeS002G024082P01AtanH0_exact q11EdgeS002G024082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P01AtanDown = N3.frac (12465580039) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G024082P01AtanUp = N3.frac (99724640313) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082P01AtanH0 = N3.frac (755478818365725848899939085921322015648471769668684931958952198564293048640997416212643983970787268995954973731967) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_880ba71638261565
  have hBridge7 : q11EdgeS002G024082P01AtanP6 = N3.frac (14078289736143336983914022488762796042768998237650231289331059786129256325404765365009871867760601595981758321931771865121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b2024515da6979b8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (12465580039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12465580039 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G024082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (12465580039 : Int) * (755478818365725848899939085921322015648471769668684931958952198564293048640997416212643983970787268995954973731967 : Int) * (((315 * 2 ^ 407 : Nat) : Int) : Int) = (9417481678107098743793410777776737642758835332836964531207587693778215885285673468590909825999681739511299892295977171406713 : Int) * 137438953472 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanH0) = N3.frac (9417481678107098743793410777776737642758835332836964531207587693778215885285673468590909825999681739511299892295977171406713) (((315 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12465580039 : Int) * (14078289736143336983914022488762796042768998237650231289331059786129256325404765365009871867760601595981758321931771865121 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (175494047518126958349529102828118612156569414719278901424018492532688466723880131729545607792704202885501749145994831281754137919719 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanP6) = N3.frac (175494047518126958349529102828118612156569414719278901424018492532688466723880131729545607792704202885501749145994831281754137919719) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (175494047518126958349529102828118612156569414719278901424018492532688466723880131729545607792704202885501749145994831281754137919719 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (175494047518126958349529102828118612156569414719278901424018492532688466723880131729545607792704202885501749145994831281754137919719 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanP6) / (13 : Rat)) = N3.frac (175494047518126958349529102828118612156569414719278901424018492532688466723880131729545607792704202885501749145994831281754137919719) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((9417481678107098743793410777776737642758835332836964531207587693778215885285673468590909825999681739511299892295977171406713 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (175494047518126958349529102828118612156569414719278901424018492532688466723880131729545607792704202885501749145994831281754137919719 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanH0) - ((q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanP6) / (13 : Rat))) = N3.frac (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((9417481678107098743793410777776737642758835332836964531207587693778215885285673468590909825999681739511299892295977171406713 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (175494047518126958349529102828118612156569414719278901424018492532688466723880131729545607792704202885501749145994831281754137919719 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (2312585591146116378005244110376943031702786334496418475871997458425832494190070559662100252446333969332903909714238286045777758211599069039769656381 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanH0) + ((q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanP6) / (13 : Rat))) = N3.frac (2312585591146116378005244110376943031702786334496418475871997458425832494190070559662100252446333969332903909714238286045777758211599069039769656381) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((99724640313 : Int) * 137438953472 - (12465580039 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G024082P01AtanUp - q11EdgeS002G024082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((2312585591146116378005244110376943031702786334496418475871997458425832494190070559662100252446333969332903909714238286045777758211599069039769656381 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 481 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanH0) + ((q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P01AtanUp - q11EdgeS002G024082P01AtanDown)) = N3.frac (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G024082P01AtanSeries.lo = N3.frac (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f669657c55220b39
  have hBridge52 : q11EdgeS002G024082P01AtanSeries.hi = N3.frac (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_23b959466a0d7d75
  have hInt53 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanH0) - ((q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanP6) / (13 : Rat))) = q11EdgeS002G024082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanH0) + ((q11EdgeS002G024082P01AtanDown * q11EdgeS002G024082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P01AtanUp - q11EdgeS002G024082P01AtanDown)) = q11EdgeS002G024082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_08f288500c0d00c2 : q11EdgeS002G024082P01AtanShifted.lo = N3.frac (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0adb160902a15cb : q11EdgeS002G024082P01AtanShifted.hi = N3.frac (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanShifted_exact : atanS q11EdgeS002G024082P01AtanReduced = q11EdgeS002G024082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082P01AtanReduced q11EdgeS002G024082P01AtanRatio q11EdgeS002G024082P01AtanIndex q11EdgeS002G024082P01AtanSeries q11EdgeS002G024082P01AtanShifted
    q11EdgeS002G024082P01AtanIndex_exact q11EdgeS002G024082P01AtanRatio_exact q11EdgeS002G024082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P01AtanSeries.lo = N3.frac (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f669657c55220b39
  have hBridge5 : q11EdgeS002G024082P01AtanSeries.hi = N3.frac (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_23b959466a0d7d75
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411 : Int) * 1) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411 : Int) * 1 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G024082P01AtanSeries.lo) = N3.frac (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821 : Int) * 1) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821 : Int) * 1 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G024082P01AtanSeries.hi) = N3.frac (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G024082P01AtanShifted.lo = N3.frac (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_08f288500c0d00c2
  have hBridge17 : q11EdgeS002G024082P01AtanShifted.hi = N3.frac (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e0adb160902a15cb
  have hInt18 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G024082P01AtanSeries.lo) = q11EdgeS002G024082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G024082P01AtanSeries.hi) = q11EdgeS002G024082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G024082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fd3b76c6f1993508 : q11EdgeS002G024082P01AtanPositive.lo = N3.frac (721896239787720824810246698142845222515464299885624858247262319482038201882649999102769578039659852324770112065198597267768116525750796980670132690440489364961399) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b70537da4e7eba7 : q11EdgeS002G024082P01AtanPositive.hi = N3.frac (721896239788166452444823455272284500745559689086781106047527480002719381644719270757010860785265724357547758537907419891119353981357011653283247295658744508761993) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G024082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P01AtanPositive_exact : atanP q11EdgeS002G024082P01AtanMagnitude = q11EdgeS002G024082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082P01AtanMagnitude q11EdgeS002G024082P01AtanReduced q11EdgeS002G024082P01AtanShifted q11EdgeS002G024082P01AtanPositive
    q11EdgeS002G024082P01AtanReduced_exact q11EdgeS002G024082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P01AtanMagnitude = N3.frac (50700288978749053663) (4598467132500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4598467132500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4598467132499999999 rfl
  have hInt7 : (1 : Int) * 4598467132500000000 < (50700288978749053663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46101821846249053662 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082P01AtanShifted.lo = N3.frac (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_08f288500c0d00c2
  have hBridge24 : q11EdgeS002G024082P01AtanShifted.hi = N3.frac (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e0adb160902a15cb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) - (2312585591169369538755169971445688976962953354560310361590861266682494231421669918137290600071496097088160642534326743279978226950957070552810101821 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (721896239787720824810246698142845222515464299885624858247262319482038201882649999102769578039659852324770112065198597267768116525750796980670132690440489364961399 : Int) * 100000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P01AtanShifted.hi) = N3.frac (721896239787720824810246698142845222515464299885624858247262319482038201882649999102769578039659852324770112065198597267768116525750796980670132690440489364961399) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) - (2312585591146005816755307690393182828368004619770759837140724312717935362539774965928064207963344355599994506066420419943815781467891563932880233411 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (721896239788166452444823455272284500745559689086781106047527480002719381644719270757010860785265724357547758537907419891119353981357011653283247295658744508761993 : Int) * 200000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P01AtanShifted.lo) = N3.frac (721896239788166452444823455272284500745559689086781106047527480002719381644719270757010860785265724357547758537907419891119353981357011653283247295658744508761993) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082P01AtanPositive.lo = N3.frac (721896239787720824810246698142845222515464299885624858247262319482038201882649999102769578039659852324770112065198597267768116525750796980670132690440489364961399) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fd3b76c6f1993508
  have hBridge46 : q11EdgeS002G024082P01AtanPositive.hi = N3.frac (721896239788166452444823455272284500745559689086781106047527480002719381644719270757010860785265724357547758537907419891119353981357011653283247295658744508761993) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5b70537da4e7eba7
  have hInt47 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (721896239787720824810246698142845222515464299885624858247262319482038201882649999102769578039659852324770112065198597267768116525750796980670132690440489364961399 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (721896239787720824810246698142845222515464299885624858247262319482038201882649999102769578039659852324770112065198597267768116525750796980670132690440489364961399 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P01AtanShifted.hi) = q11EdgeS002G024082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (721896239788166452444823455272284500745559689086781106047527480002719381644719270757010860785265724357547758537907419891119353981357011653283247295658744508761993 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (721896239788166452444823455272284500745559689086781106047527480002719381644719270757010860785265724357547758537907419891119353981357011653283247295658744508761993 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P01AtanShifted.lo) = q11EdgeS002G024082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082P01AtanValue_exact : atanI q11EdgeS002G024082P01AtanArgument = q11EdgeS002G024082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082P01AtanArgument q11EdgeS002G024082P01AtanMagnitude q11EdgeS002G024082P01AtanPositive q11EdgeS002G024082P01AtanValue
    q11EdgeS002G024082P01AtanMagnitude_exact q11EdgeS002G024082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P01AtanArgument = N3.frac (50700288978749053663) (4598467132500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4598467132500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4598467132499999999 rfl
  have hInt7 : (0 : Int) * 4598467132500000000 ≤ (50700288978749053663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50700288978749053663 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P01AtanPositive.lo = N3.frac (721896239787720824810246698142845222515464299885624858247262319482038201882649999102769578039659852324770112065198597267768116525750796980670132690440489364961399) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fd3b76c6f1993508
  have hBridge10 : q11EdgeS002G024082P01AtanPositive.hi = N3.frac (721896239788166452444823455272284500745559689086781106047527480002719381644719270757010860785265724357547758537907419891119353981357011653283247295658744508761993) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5b70537da4e7eba7
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1627656299443 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) ≤ (721896239787720824810246698142845222515464299885624858247262319482038201882649999102769578039659852324770112065198597267768116525750796980670132690440489364961399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 103092134631876606654799736456338257845106770627040550075073167652761000584329677348155334782635636554444084355541183608956959460726939437054376126724353896218624 rfl
  have hInt13 : (721896239787720824810246698142845222515464299885624858247262319482038201882649999102769578039659852324770112065198597267768116525750796980670132690440489364961399 : Int) * 1099511627776 < ((1627656299443 : Int)+1) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 384561991098408587265627229486159606765203188563826182055673587934469577665294201679884730679286040916697398300638630567864156430031022916814423873275646103781375 rfl
  have hBridge14 : (rdn q11EdgeS002G024082P01AtanPositive.lo) = N3.frac (1627656299443) 1099511627776 := root129_rdn_cert (1627656299443 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1627656299445 : Int)-1) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) < (721896239788166452444823455272284500745559689086781106047527480002719381644719270757010860785265724357547758537907419891119353981357011653283247295658744508761993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 105410774777050144939566707436582045550355131618139786460422084586383680960274844199490139424018058957644924376735012429625475116509544151948913037400417991917567 rfl
  have hInt17 : (721896239788166452444823455272284500745559689086781106047527480002719381644719270757010860785265724357547758537907419891119353981357011653283247295658744508761993 : Int) * 1099511627776 ≤ (1627656299445 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 382243350953235048980860258505915819059954827572726945670324671000846897289349034828549926037903618513496558279444801747195640774248418201919886962599582008082432 rfl
  have hBridge18 : (rup q11EdgeS002G024082P01AtanPositive.hi) = N3.frac (1627656299445) 1099511627776 := root129_rup_cert (1627656299445 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082P01AtanValue.lo = N3.frac (1627656299443) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G024082P01AtanValue.hi = N3.frac (1627656299445) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1627656299443 : Int) * 1099511627776 = (1627656299443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082P01AtanPositive.lo) = q11EdgeS002G024082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1627656299445 : Int) * 1099511627776 = (1627656299445 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082P01AtanPositive.hi) = q11EdgeS002G024082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082P01 : EV := ⟨⟨((-178364472195 : Rat) / 549755813888), ((-356728944387 : Rat) / 1099511627776)⟩, ⟨((774849071081 : Rat) / 1099511627776), ((387424535541 : Rat) / 549755813888)⟩, ⟨((1627656299443 : Rat) / 1099511627776), ((1627656299445 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G024082P01AtU_exact : edge q11EdgeS002G024082P01U q11EdgeS002G024082Y = q11EdgeS002G024082P01 := by
  refine q11Edge082_exact q11EdgeS002G024082P01U q11EdgeS002G024082Y q11EdgeS002G024082P01LogArgument q11EdgeS002G024082P01AtanArgument q11EdgeS002G024082P01LogValue q11EdgeS002G024082P01AtanValue q11EdgeS002G024082P01
    q11EdgeS002G024082P01LogArgument_exact q11EdgeS002G024082P01AtanArgument_exact q11EdgeS002G024082P01LogValue_exact q11EdgeS002G024082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P01U = N3.frac (50700288978749053663) (25161292881285122500) := rfl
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
  have hInt18 : (0 : Int) * 25161292881285122500 ≤ (50700288978749053663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50700288978749053663 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082P01LogValue.lo = N3.frac (774849071081) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G024082P01LogValue.hi = N3.frac (387424535541) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (774849071081 : Int) * (1099511627776 : Int) = (774849071081 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.lo) = N3.frac (774849071081) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (387424535541 : Int) * (549755813888 : Int) = (387424535541 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.hi) = N3.frac (387424535541) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082P01AtanValue.lo = N3.frac (1627656299443) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G024082P01AtanValue.hi = N3.frac (1627656299445) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((774849071081 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-324662556695 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.lo) - (1 : Rat)) = N3.frac (-324662556695) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5533026818570097233349312512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (50700288978749053663 : Int) * (-324662556695 : Int) * (5533026818570097233349312512000 : Int) = (-3292097089003199657008266984757 : Int) * 25161292881285122500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3292097089003199657008266984757) (5533026818570097233349312512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (1627656299443 : Int) * (172907088080315538542166016 : Int) = (46779524974970084732484375 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082P01AtanValue.lo) = N3.frac (46779524974970084732484375) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5533026818570097233349312512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5533026818570097233349312512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3292097089003199657008266984757 : Int) * 172907088080315538542166016 + (46779524974970084732484375 : Int) * 5533026818570097233349312512000) * (5533026818570097233349312512000 : Int) = (-1795152289804156945568766984757 : Int) * 5533026818570097233349312512000 * 172907088080315538542166016 := rfl
  have hBridge57 : ((q11EdgeS002G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P01AtanValue.lo)) = N3.frac (-1795152289804156945568766984757) (5533026818570097233349312512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((387424535541 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-162331278347 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.hi) - (1 : Rat)) = N3.frac (-162331278347) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25161292881285122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13832567046425243083373281280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (50700288978749053663 : Int) * (-162331278347 : Int) * (13832567046425243083373281280000 : Int) = (-8230242722482648998031292935061 : Int) * 25161292881285122500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.hi) - (1 : Rat))) = N3.frac (-8230242722482648998031292935061) (13832567046425243083373281280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (1627656299445 : Int) * (172907088080315538542166016 : Int) = (46779524975027565571640625 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082P01AtanValue.hi) = N3.frac (46779524975027565571640625) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13832567046425243083373281280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13832567046425243083373281280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8230242722482648998031292935061 : Int) * 172907088080315538542166016 + (46779524975027565571640625 : Int) * 13832567046425243083373281280000) * (13832567046425243083373281280000 : Int) = (-4487880724480443752300042935061 : Int) * 13832567046425243083373281280000 * 172907088080315538542166016 := rfl
  have hBridge77 : ((q11EdgeS002G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P01AtanValue.hi)) = N3.frac (-4487880724480443752300042935061) (13832567046425243083373281280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5533026818570097233349312512000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-356728944390 : Int) * 5533026818570097233349312512000 ≤ (-1795152289804156945568766984757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1688543798668538982562757869568 rfl
  have hInt80 : (-1795152289804156945568766984757 : Int) * 1099511627776 < ((-356728944390 : Int)+1) * 5533026818570097233349312512000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3844483019901558250786554642431 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P01AtanValue.lo))) = N3.frac (-356728944390) 1099511627776 := root129_rdn_cert (-356728944390 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13832567046425243083373281280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-356728944387 : Int)-1) * 13832567046425243083373281280000 < (-4487880724480443752300042935061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9485072117819353694592684785663 rfl
  have hInt84 : (-4487880724480443752300042935061 : Int) * 1099511627776 ≤ (-356728944387 : Int) * 13832567046425243083373281280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4347494928605889388780596494336 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P01AtanValue.hi))) = N3.frac (-356728944387) 1099511627776 := root129_rup_cert (-356728944387 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082P01.g.lo = N3.frac (-178364472195) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-356728944390 : Int) * 549755813888 = (-178364472195 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P01AtanValue.lo))) = q11EdgeS002G024082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082P01.g.hi = N3.frac (-356728944387) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-356728944387 : Int) * 1099511627776 = (-356728944387 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P01AtanValue.hi))) = q11EdgeS002G024082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082P01.l.lo = N3.frac (774849071081) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (774849071081 : Int) * 1099511627776 = (774849071081 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.lo) = q11EdgeS002G024082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082P01.l.hi = N3.frac (387424535541) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (387424535541 : Int) * 549755813888 = (387424535541 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P01LogValue.hi) = q11EdgeS002G024082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082P01.a.lo = N3.frac (1627656299443) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1627656299443 : Int) * 1099511627776 = (1627656299443 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G024082P01AtanValue.lo = q11EdgeS002G024082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082P01.a.hi = N3.frac (1627656299445) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1627656299445 : Int) * 1099511627776 = (1627656299445 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G024082P01AtanValue.hi = q11EdgeS002G024082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082P01_exact : edge (q11EdgeS002G024082X - pinnedEdge 1) q11EdgeS002G024082Y = q11EdgeS002G024082P01 := by
  rw [q11EdgeS002G024082P01U_exact]
  exact q11EdgeS002G024082P01AtU_exact

end Li2Lean.P0.Q11Data
end
