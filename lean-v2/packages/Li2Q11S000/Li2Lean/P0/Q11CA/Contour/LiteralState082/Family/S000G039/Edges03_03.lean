/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G039.Coordinates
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
def q11EdgeS000G039082P03U : Rat := ((2225860054077306968919 : Rat) / 1251148021056105561250)
def q11EdgeS000G039082P03LogArgument : Rat := ((4961978401862435871220125940695443232028561 : Rat) / 1565371370592609164853211406503177501562500)
def q11EdgeS000G039082P03AtanArgument : Rat := ((2225860054077306968919 : Rat) / 86749187462500000000)
theorem q11EdgeS000G039082P03U_exact : q11EdgeS000G039082X - pinnedEdge 3 = q11EdgeS000G039082P03U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251148021056105561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 32 - (20 : Int) * 5004592084224422245000) * (1251148021056105561250 : Int) = (2225860054077306968919 : Int) * 5004592084224422245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G039082X - pinnedEdge 3) = N3.frac (2225860054077306968919) (1251148021056105561250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082P03U = N3.frac (2225860054077306968919) (1251148021056105561250) := rfl
  have hInt9 : (1251148021056105561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251148021056105561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2225860054077306968919 : Int) * 1251148021056105561250 = (2225860054077306968919 : Int) * 1251148021056105561250 := rfl
  have hBridge12 : (q11EdgeS000G039082X - pinnedEdge 3) = q11EdgeS000G039082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082P03LogArgument_exact : q11EdgeS000G039082P03U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082P03LogArgument := by
  have hBridge1 : q11EdgeS000G039082P03U = N3.frac (2225860054077306968919) (1251148021056105561250) := rfl
  have hInt2 : (1251148021056105561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251148021056105561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565371370592609164853211406503177501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2225860054077306968919 : Int) * (2225860054077306968919 : Int) * (1565371370592609164853211406503177501562500 : Int) = (4954452980337031904031219690695443232028561 : Int) * 1251148021056105561250 * 1251148021056105561250 := rfl
  have hBridge6 : (q11EdgeS000G039082P03U * q11EdgeS000G039082P03U) = N3.frac (4954452980337031904031219690695443232028561) (1565371370592609164853211406503177501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03U ^ 2) = (q11EdgeS000G039082P03U * q11EdgeS000G039082P03U) := pow_two q11EdgeS000G039082P03U
  have hBridge8 : (q11EdgeS000G039082P03U ^ 2) = N3.frac (4954452980337031904031219690695443232028561) (1565371370592609164853211406503177501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt10 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69399349970000000 : Int) * (69399349970000000 : Int) * (1001837677179269865506055300162033601 : Int) = (4816269776258539000900000000000000 : Int) * 1000918416844884449 * 1000918416844884449 := rfl
  have hBridge14 : (q11EdgeS000G039082Y * q11EdgeS000G039082Y) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G039082Y ^ 2) = (q11EdgeS000G039082Y * q11EdgeS000G039082Y) := pow_two q11EdgeS000G039082Y
  have hBridge16 : (q11EdgeS000G039082Y ^ 2) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := hBridge15.trans hBridge14
  have hInt17 : (1565371370592609164853211406503177501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565371370592609164853211406503177501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4954452980337031904031219690695443232028561 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 1565371370592609164853211406503177501562500) * (1565371370592609164853211406503177501562500 : Int) = (4961978401862435871220125940695443232028561 : Int) * 1565371370592609164853211406503177501562500 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082P03U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (4961978401862435871220125940695443232028561) (1565371370592609164853211406503177501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082P03LogArgument = N3.frac (4961978401862435871220125940695443232028561) (1565371370592609164853211406503177501562500) := rfl
  have hInt23 : (1565371370592609164853211406503177501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565371370592609164853211406503177501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4961978401862435871220125940695443232028561 : Int) * 1565371370592609164853211406503177501562500 = (4961978401862435871220125940695443232028561 : Int) * 1565371370592609164853211406503177501562500 := rfl
  have hBridge26 : ((q11EdgeS000G039082P03U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082P03AtanArgument_exact : q11EdgeS000G039082P03U / q11EdgeS000G039082Y = q11EdgeS000G039082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G039082P03U = N3.frac (2225860054077306968919) (1251148021056105561250) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (1251148021056105561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86749187462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2225860054077306968919 : Int) * 1000918416844884449 * (86749187462500000000 : Int) = (2225860054077306968919 : Int) * 1251148021056105561250 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082P03U / q11EdgeS000G039082Y) = N3.frac (2225860054077306968919) (86749187462500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082P03AtanArgument = N3.frac (2225860054077306968919) (86749187462500000000) := rfl
  have hInt10 : (86749187462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (86749187462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2225860054077306968919 : Int) * 86749187462500000000 = (2225860054077306968919 : Int) * 86749187462500000000 := rfl
  have hBridge13 : (q11EdgeS000G039082P03U / q11EdgeS000G039082Y) = q11EdgeS000G039082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082P03LogK : Int := 2
def q11EdgeS000G039082P03LogDown : Rat := ((871319268403 : Rat) / 1099511627776)
def q11EdgeS000G039082P03LogUp : Rat := ((217829817101 : Rat) / 274877906944)
def q11EdgeS000G039082P03LogY : Rat := ((-228192359373 : Rat) / 1970830896179)
theorem q11EdgeS000G039082P03LogK_exact : logRed q11EdgeS000G039082P03LogArgument = q11EdgeS000G039082P03LogK := by
  have hBridge1 : q11EdgeS000G039082P03LogArgument = N3.frac (4961978401862435871220125940695443232028561) (1565371370592609164853211406503177501562500) := rfl
  have hInt2 : (1565371370592609164853211406503177501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (311415834491312843262434037137620109739041 : Int) * 4961978401862435871220125940695443232028561 + (-987138690391963602877111283138529917340652 : Int) * 1565371370592609164853211406503177501562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082P03LogArgument.num = (4961978401862435871220125940695443232028561 : Int) ∧ q11EdgeS000G039082P03LogArgument.den = (1565371370592609164853211406503177501562500 : Nat) := N3.canonical hInt2 (311415834491312843262434037137620109739041) (-987138690391963602877111283138529917340652) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4961978401862435871220125940695443232028561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4961978401862435871220125940695443232028561 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4961978401862435871220125940695443232028561 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565371370592609164853211406503177501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565371370592609164853211406503177501562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565371370592609164853211406503177501562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565371370592609164853211406503177501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3130742741185218329706422813006355003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4961978401862435871220125940695443232028561 : Int) * 1 * (3130742741185218329706422813006355003125000 : Int) = (4961978401862435871220125940695443232028561 : Int) * 1565371370592609164853211406503177501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082P03LogArgument / pow2z (1 : Int)) = N3.frac (4961978401862435871220125940695443232028561) (3130742741185218329706422813006355003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3130742741185218329706422813006355003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3130742741185218329706422813006355003124999 rfl
  have hInt41 : (4 : Int) * 3130742741185218329706422813006355003125000 < (4961978401862435871220125940695443232028561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2362964240846434294834686570060909683585682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G039082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G039082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4961978401862435871220125940695443232028561 : Int) - (Nat.log2 1565371370592609164853211406503177501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G039082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G039082P03LogDown_exact : rdn (q11EdgeS000G039082P03LogArgument / pow2z q11EdgeS000G039082P03LogK) = q11EdgeS000G039082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G039082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P03LogArgument = N3.frac (4961978401862435871220125940695443232028561) (1565371370592609164853211406503177501562500) := rfl
  have hInt10 : (1565371370592609164853211406503177501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4961978401862435871220125940695443232028561 : Int) * 1 * (6261485482370436659412845626012710006250000 : Int) = (4961978401862435871220125940695443232028561 : Int) * 1565371370592609164853211406503177501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P03LogArgument / pow2z q11EdgeS000G039082P03LogK) = N3.frac (4961978401862435871220125940695443232028561) (6261485482370436659412845626012710006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6261485482370436659412845626012710006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871319268403 : Int) * 6261485482370436659412845626012710006250000 ≤ (4961978401862435871220125940695443232028561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6107510478401449867997000888378006114160336 rfl
  have hInt18 : (4961978401862435871220125940695443232028561 : Int) * 1099511627776 < ((871319268403 : Int)+1) * 6261485482370436659412845626012710006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153975003968986791415844737634703892089663 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082P03LogArgument / pow2z q11EdgeS000G039082P03LogK)) = N3.frac (871319268403) 1099511627776 := root129_rdn_cert (871319268403 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P03LogDown = N3.frac (871319268403) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871319268403 : Int) * 1099511627776 = (871319268403 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082P03LogArgument / pow2z q11EdgeS000G039082P03LogK)) = q11EdgeS000G039082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P03LogUp_exact : rup (q11EdgeS000G039082P03LogArgument / pow2z q11EdgeS000G039082P03LogK) = q11EdgeS000G039082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G039082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P03LogArgument = N3.frac (4961978401862435871220125940695443232028561) (1565371370592609164853211406503177501562500) := rfl
  have hInt10 : (1565371370592609164853211406503177501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4961978401862435871220125940695443232028561 : Int) * 1 * (6261485482370436659412845626012710006250000 : Int) = (4961978401862435871220125940695443232028561 : Int) * 1565371370592609164853211406503177501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P03LogArgument / pow2z q11EdgeS000G039082P03LogK) = N3.frac (4961978401862435871220125940695443232028561) (6261485482370436659412845626012710006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6261485482370436659412845626012710006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871319268404 : Int)-1) * 6261485482370436659412845626012710006250000 < (4961978401862435871220125940695443232028561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6107510478401449867997000888378006114160335 rfl
  have hInt18 : (4961978401862435871220125940695443232028561 : Int) * 1099511627776 ≤ (871319268404 : Int) * 6261485482370436659412845626012710006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153975003968986791415844737634703892089664 rfl
  have hBridge19 : (rup (q11EdgeS000G039082P03LogArgument / pow2z q11EdgeS000G039082P03LogK)) = N3.frac (871319268404) 1099511627776 := root129_rup_cert (871319268404 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P03LogUp = N3.frac (217829817101) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871319268404 : Int) * 274877906944 = (217829817101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082P03LogArgument / pow2z q11EdgeS000G039082P03LogK)) = q11EdgeS000G039082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P03LogY_exact : logCoordinate q11EdgeS000G039082P03LogDown = q11EdgeS000G039082P03LogY := by
  have hBridge1 : q11EdgeS000G039082P03LogDown = N3.frac (871319268403) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((871319268403 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-228192359373 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082P03LogDown - (1 : Rat)) = N3.frac (-228192359373) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((871319268403 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1970830896179 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082P03LogDown + (1 : Rat)) = N3.frac (1970830896179) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-228192359373 : Int) * 1099511627776 * (1970830896179 : Int) = (-228192359373 : Int) * 1099511627776 * (1970830896179 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082P03LogDown - (1 : Rat)) / (q11EdgeS000G039082P03LogDown + (1 : Rat))) = N3.frac (-228192359373) (1970830896179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082P03LogDown = ((q11EdgeS000G039082P03LogDown - (1 : Rat)) / (q11EdgeS000G039082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082P03LogDown = N3.frac (-228192359373) (1970830896179) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt23 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-228192359373 : Int) * 1970830896179 = (-228192359373 : Int) * 1970830896179 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082P03LogDown = q11EdgeS000G039082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082P03LogH0 : Rat := ((31082344403758227883904963782719288583397982701561350071419258740214592554365101215500291543579455939671862527391733146013892 : Rat) / 30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035)
def q11EdgeS000G039082P03LogH1 : Rat := ((8031114612206158982057352766339519624287450207804221282306133626953428162190228677880138419372195299 : Rat) / 23899245740872884267378593055348523589312866999279974366613031489982296581583485129175490080072704905)
def q11EdgeS000G039082P03LogH2 : Rat := ((414168025687762962199110653107689394091573713863069701756292360560569149472 : Rat) / 2050993179709519043114706911801861977900296099350424085599029820656586412235)
def q11EdgeS000G039082P03LogH3 : Rat := ((15245846458424719545942442983876826470316819839445 : Rat) / 105607676547401985368600210337350125883118883211767)
def q11EdgeS000G039082P03LogH4 : Rat := ((3926778582777897315761692 : Rat) / 34957569792003482491200369)
def q11EdgeS000G039082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P03LogP1 : Rat := ((52071752876216380953129 : Rat) / 3884174421333720276800041)
def q11EdgeS000G039082P03LogP2 : Rat := ((2711467447601748942412860074614885014494890641 : Rat) / 15086810935343140766942887191050017983302697601681)
def q11EdgeS000G039082P03LogP3 : Rat := ((141190862863423459705407128271079875741905702299844376933400201765689 : Rat) / 58599805134557686946134483194338913654294174267154973874257994875902468921)
def q11EdgeS000G039082P03LogP4 : Rat := ((7352055719403943146600397242663499147259587912851845690804690470380716741684424694549390881 : Rat) / 227611864198789373975034219574747843707741590469333089205838395142688538872223667896909429334025761)
def q11EdgeS000G039082P03LogP5 : Rat := ((382834428552975370373751865741227852952995545867720241573033997914480030163712093504875509232100545645997161016649 : Rat) / 884084180913022039883824340466212358464805490474194196558118796119302191917098592298801362885091575623524270905853339856201)
def q11EdgeS000G039082P03LogP6 : Rat := ((19934859756118049839157467772731481541449279833245382838144596788175002739454898542955742910579925072159253102006169486356934593257644721 : Rat) / 3433937161808133450694823554222005190149677380952639084903596175323346092103902480922173598942926400451994356991498982879695870246744009903370904241)
theorem q11EdgeS000G039082P03LogH6_exact : hsum (q11EdgeS000G039082P03LogY ^ 2) 6 0 = q11EdgeS000G039082P03LogH6 := by
  have hBridge1 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt2 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge6 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge8 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082P03LogH5_exact : hsum (q11EdgeS000G039082P03LogY ^ 2) 5 1 = q11EdgeS000G039082P03LogH5 := by
  have hBridge1 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt2 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge6 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge8 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52071752876216380953129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3884174421333720276800041 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH6)) = q11EdgeS000G039082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P03LogY ^ 2) 5 0 q11EdgeS000G039082P03LogH6 q11EdgeS000G039082P03LogH5 q11EdgeS000G039082P03LogH6_exact hBridge32
theorem q11EdgeS000G039082P03LogH4_exact : hsum (q11EdgeS000G039082P03LogY ^ 2) 4 2 = q11EdgeS000G039082P03LogH4 := by
  have hBridge1 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt2 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge6 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge8 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P03LogH4 = N3.frac (3926778582777897315761692) (34957569792003482491200369) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52071752876216380953129 : Int) * (1 : Int) * (3884174421333720276800041 : Int) = (4733795716019670995739 : Int) * 3884174421333720276800041 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH5) = N3.frac (4733795716019670995739) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34957569792003482491200369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3884174421333720276800041 + (4733795716019670995739 : Int) * 9) * (34957569792003482491200369 : Int) = (3926778582777897315761692 : Int) * 9 * 3884174421333720276800041 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH5)) = N3.frac (3926778582777897315761692) (34957569792003482491200369) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34957569792003482491200369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34957569792003482491200369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3926778582777897315761692 : Int) * 34957569792003482491200369 = (3926778582777897315761692 : Int) * 34957569792003482491200369 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH5)) = q11EdgeS000G039082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P03LogY ^ 2) 4 1 q11EdgeS000G039082P03LogH5 q11EdgeS000G039082P03LogH4 q11EdgeS000G039082P03LogH5_exact hBridge32
theorem q11EdgeS000G039082P03LogH3_exact : hsum (q11EdgeS000G039082P03LogY ^ 2) 3 3 = q11EdgeS000G039082P03LogH3 := by
  have hBridge1 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt2 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge6 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge8 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P03LogH3 = N3.frac (15245846458424719545942442983876826470316819839445) (105607676547401985368600210337350125883118883211767) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P03LogH4 = N3.frac (3926778582777897315761692) (34957569792003482491200369) := rfl
  have hInt19 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34957569792003482491200369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15086810935343140766942887191050017983302697601681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52071752876216380953129 : Int) * (3926778582777897315761692 : Int) * (15086810935343140766942887191050017983302697601681 : Int) = (22719360440225539857079398975258355287731748252 : Int) * 3884174421333720276800041 * 34957569792003482491200369 := rfl
  have hBridge23 : ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH4) = N3.frac (22719360440225539857079398975258355287731748252) (15086810935343140766942887191050017983302697601681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15086810935343140766942887191050017983302697601681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105607676547401985368600210337350125883118883211767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15086810935343140766942887191050017983302697601681 + (22719360440225539857079398975258355287731748252 : Int) * 7) * (105607676547401985368600210337350125883118883211767 : Int) = (15245846458424719545942442983876826470316819839445 : Int) * 7 * 15086810935343140766942887191050017983302697601681 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH4)) = N3.frac (15245846458424719545942442983876826470316819839445) (105607676547401985368600210337350125883118883211767) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105607676547401985368600210337350125883118883211767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105607676547401985368600210337350125883118883211767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15245846458424719545942442983876826470316819839445 : Int) * 105607676547401985368600210337350125883118883211767 = (15245846458424719545942442983876826470316819839445 : Int) * 105607676547401985368600210337350125883118883211767 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH4)) = q11EdgeS000G039082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P03LogY ^ 2) 3 2 q11EdgeS000G039082P03LogH4 q11EdgeS000G039082P03LogH3 q11EdgeS000G039082P03LogH4_exact hBridge32
theorem q11EdgeS000G039082P03LogH2_exact : hsum (q11EdgeS000G039082P03LogY ^ 2) 2 4 = q11EdgeS000G039082P03LogH2 := by
  have hBridge1 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt2 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge6 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge8 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P03LogH2 = N3.frac (414168025687762962199110653107689394091573713863069701756292360560569149472) (2050993179709519043114706911801861977900296099350424085599029820656586412235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P03LogH3 = N3.frac (15245846458424719545942442983876826470316819839445) (105607676547401985368600210337350125883118883211767) := rfl
  have hInt19 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105607676547401985368600210337350125883118883211767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (410198635941903808622941382360372395580059219870084817119805964131317282447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52071752876216380953129 : Int) * (15245846458424719545942442983876826470316819839445 : Int) * (410198635941903808622941382360372395580059219870084817119805964131317282447 : Int) = (793877949171830715233854149463399702302898798596976927297279285850373405 : Int) * 3884174421333720276800041 * 105607676547401985368600210337350125883118883211767 := rfl
  have hBridge23 : ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH3) = N3.frac (793877949171830715233854149463399702302898798596976927297279285850373405) (410198635941903808622941382360372395580059219870084817119805964131317282447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (410198635941903808622941382360372395580059219870084817119805964131317282447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2050993179709519043114706911801861977900296099350424085599029820656586412235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 410198635941903808622941382360372395580059219870084817119805964131317282447 + (793877949171830715233854149463399702302898798596976927297279285850373405 : Int) * 5) * (2050993179709519043114706911801861977900296099350424085599029820656586412235 : Int) = (414168025687762962199110653107689394091573713863069701756292360560569149472 : Int) * 5 * 410198635941903808622941382360372395580059219870084817119805964131317282447 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH3)) = N3.frac (414168025687762962199110653107689394091573713863069701756292360560569149472) (2050993179709519043114706911801861977900296099350424085599029820656586412235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2050993179709519043114706911801861977900296099350424085599029820656586412235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2050993179709519043114706911801861977900296099350424085599029820656586412235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (414168025687762962199110653107689394091573713863069701756292360560569149472 : Int) * 2050993179709519043114706911801861977900296099350424085599029820656586412235 = (414168025687762962199110653107689394091573713863069701756292360560569149472 : Int) * 2050993179709519043114706911801861977900296099350424085599029820656586412235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH3)) = q11EdgeS000G039082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P03LogY ^ 2) 2 3 q11EdgeS000G039082P03LogH3 q11EdgeS000G039082P03LogH2 q11EdgeS000G039082P03LogH3_exact hBridge32
theorem q11EdgeS000G039082P03LogH1_exact : hsum (q11EdgeS000G039082P03LogY ^ 2) 1 5 = q11EdgeS000G039082P03LogH1 := by
  have hBridge1 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt2 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge6 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge8 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P03LogH1 = N3.frac (8031114612206158982057352766339519624287450207804221282306133626953428162190228677880138419372195299) (23899245740872884267378593055348523589312866999279974366613031489982296581583485129175490080072704905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P03LogH2 = N3.frac (414168025687762962199110653107689394091573713863069701756292360560569149472) (2050993179709519043114706911801861977900296099350424085599029820656586412235) := rfl
  have hInt19 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2050993179709519043114706911801861977900296099350424085599029820656586412235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7966415246957628089126197685116174529770955666426658122204343829994098860527828376391830026690901635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52071752876216380953129 : Int) * (414168025687762962199110653107689394091573713863069701756292360560569149472 : Int) * (7966415246957628089126197685116174529770955666426658122204343829994098860527828376391830026690901635 : Int) = (21566455082843630977051693741115031505498180459187720033929932319776433887466767162769464227097888 : Int) * 3884174421333720276800041 * 2050993179709519043114706911801861977900296099350424085599029820656586412235 := rfl
  have hBridge23 : ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH2) = N3.frac (21566455082843630977051693741115031505498180459187720033929932319776433887466767162769464227097888) (7966415246957628089126197685116174529770955666426658122204343829994098860527828376391830026690901635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7966415246957628089126197685116174529770955666426658122204343829994098860527828376391830026690901635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23899245740872884267378593055348523589312866999279974366613031489982296581583485129175490080072704905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7966415246957628089126197685116174529770955666426658122204343829994098860527828376391830026690901635 + (21566455082843630977051693741115031505498180459187720033929932319776433887466767162769464227097888 : Int) * 3) * (23899245740872884267378593055348523589312866999279974366613031489982296581583485129175490080072704905 : Int) = (8031114612206158982057352766339519624287450207804221282306133626953428162190228677880138419372195299 : Int) * 3 * 7966415246957628089126197685116174529770955666426658122204343829994098860527828376391830026690901635 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH2)) = N3.frac (8031114612206158982057352766339519624287450207804221282306133626953428162190228677880138419372195299) (23899245740872884267378593055348523589312866999279974366613031489982296581583485129175490080072704905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23899245740872884267378593055348523589312866999279974366613031489982296581583485129175490080072704905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23899245740872884267378593055348523589312866999279974366613031489982296581583485129175490080072704905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8031114612206158982057352766339519624287450207804221282306133626953428162190228677880138419372195299 : Int) * 23899245740872884267378593055348523589312866999279974366613031489982296581583485129175490080072704905 = (8031114612206158982057352766339519624287450207804221282306133626953428162190228677880138419372195299 : Int) * 23899245740872884267378593055348523589312866999279974366613031489982296581583485129175490080072704905 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH2)) = q11EdgeS000G039082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P03LogY ^ 2) 1 4 q11EdgeS000G039082P03LogH2 q11EdgeS000G039082P03LogH1 q11EdgeS000G039082P03LogH2_exact hBridge32
theorem q11EdgeS000G039082P03LogH0_exact : hsum (q11EdgeS000G039082P03LogY ^ 2) 0 6 = q11EdgeS000G039082P03LogH0 := by
  have hBridge1 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt2 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge6 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge8 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P03LogH0 = N3.frac (31082344403758227883904963782719288583397982701561350071419258740214592554365101215500291543579455939671862527391733146013892) (30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P03LogH1 = N3.frac (8031114612206158982057352766339519624287450207804221282306133626953428162190228677880138419372195299) (23899245740872884267378593055348523589312866999279974366613031489982296581583485129175490080072704905) := rfl
  have hInt19 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23899245740872884267378593055348523589312866999279974366613031489982296581583485129175490080072704905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52071752876216380953129 : Int) * (8031114612206158982057352766339519624287450207804221282306133626953428162190228677880138419372195299 : Int) * (30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035 : Int) = (139398071802456487971111866401856037129790534964553191885100876039015837266650485042243842601250792848513045686866251046857 : Int) * 3884174421333720276800041 * 23899245740872884267378593055348523589312866999279974366613031489982296581583485129175490080072704905 := rfl
  have hBridge23 : ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH1) = N3.frac (139398071802456487971111866401856037129790534964553191885100876039015837266650485042243842601250792848513045686866251046857) (30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035 + (139398071802456487971111866401856037129790534964553191885100876039015837266650485042243842601250792848513045686866251046857 : Int) * 1) * (30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035 : Int) = (31082344403758227883904963782719288583397982701561350071419258740214592554365101215500291543579455939671862527391733146013892 : Int) * 1 * 30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH1)) = N3.frac (31082344403758227883904963782719288583397982701561350071419258740214592554365101215500291543579455939671862527391733146013892) (30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31082344403758227883904963782719288583397982701561350071419258740214592554365101215500291543579455939671862527391733146013892 : Int) * 30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035 = (31082344403758227883904963782719288583397982701561350071419258740214592554365101215500291543579455939671862527391733146013892 : Int) * 30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P03LogY ^ 2) * q11EdgeS000G039082P03LogH1)) = q11EdgeS000G039082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P03LogY ^ 2) 0 5 q11EdgeS000G039082P03LogH1 q11EdgeS000G039082P03LogH0 q11EdgeS000G039082P03LogH1_exact hBridge32
theorem q11EdgeS000G039082P03LogP0_exact : (q11EdgeS000G039082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P03LogP0 := by
  have hBridge1 : q11EdgeS000G039082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082P03LogP1_exact : (q11EdgeS000G039082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P03LogP1 := by
  have hBridge1 : q11EdgeS000G039082P03LogP1 = N3.frac (52071752876216380953129) (3884174421333720276800041) := rfl
  have hBridge2 : q11EdgeS000G039082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt4 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge8 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge10 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52071752876216380953129 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1 * 3884174421333720276800041 := rfl
  have hBridge15 : (q11EdgeS000G039082P03LogP0 * (q11EdgeS000G039082P03LogY ^ 2)) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52071752876216380953129 : Int) * 3884174421333720276800041 = (52071752876216380953129 : Int) * 3884174421333720276800041 := rfl
  have hBridge19 : (q11EdgeS000G039082P03LogP0 * (q11EdgeS000G039082P03LogY ^ 2)) = q11EdgeS000G039082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P03LogY ^ 2) 0 q11EdgeS000G039082P03LogP0 q11EdgeS000G039082P03LogP1 q11EdgeS000G039082P03LogP0_exact hBridge19
theorem q11EdgeS000G039082P03LogP2_exact : (q11EdgeS000G039082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P03LogP2 := by
  have hBridge1 : q11EdgeS000G039082P03LogP2 = N3.frac (2711467447601748942412860074614885014494890641) (15086810935343140766942887191050017983302697601681) := rfl
  have hBridge2 : q11EdgeS000G039082P03LogP1 = N3.frac (52071752876216380953129) (3884174421333720276800041) := rfl
  have hBridge3 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt4 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge8 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge10 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge9.trans hBridge8
  have hInt11 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15086810935343140766942887191050017983302697601681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52071752876216380953129 : Int) * (52071752876216380953129 : Int) * (15086810935343140766942887191050017983302697601681 : Int) = (2711467447601748942412860074614885014494890641 : Int) * 3884174421333720276800041 * 3884174421333720276800041 := rfl
  have hBridge15 : (q11EdgeS000G039082P03LogP1 * (q11EdgeS000G039082P03LogY ^ 2)) = N3.frac (2711467447601748942412860074614885014494890641) (15086810935343140766942887191050017983302697601681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15086810935343140766942887191050017983302697601681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15086810935343140766942887191050017983302697601681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2711467447601748942412860074614885014494890641 : Int) * 15086810935343140766942887191050017983302697601681 = (2711467447601748942412860074614885014494890641 : Int) * 15086810935343140766942887191050017983302697601681 := rfl
  have hBridge19 : (q11EdgeS000G039082P03LogP1 * (q11EdgeS000G039082P03LogY ^ 2)) = q11EdgeS000G039082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P03LogY ^ 2) 1 q11EdgeS000G039082P03LogP1 q11EdgeS000G039082P03LogP2 q11EdgeS000G039082P03LogP1_exact hBridge19
theorem q11EdgeS000G039082P03LogP3_exact : (q11EdgeS000G039082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P03LogP3 := by
  have hBridge1 : q11EdgeS000G039082P03LogP3 = N3.frac (141190862863423459705407128271079875741905702299844376933400201765689) (58599805134557686946134483194338913654294174267154973874257994875902468921) := rfl
  have hBridge2 : q11EdgeS000G039082P03LogP2 = N3.frac (2711467447601748942412860074614885014494890641) (15086810935343140766942887191050017983302697601681) := rfl
  have hBridge3 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt4 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge8 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge10 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge9.trans hBridge8
  have hInt11 : (15086810935343140766942887191050017983302697601681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58599805134557686946134483194338913654294174267154973874257994875902468921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2711467447601748942412860074614885014494890641 : Int) * (52071752876216380953129 : Int) * (58599805134557686946134483194338913654294174267154973874257994875902468921 : Int) = (141190862863423459705407128271079875741905702299844376933400201765689 : Int) * 15086810935343140766942887191050017983302697601681 * 3884174421333720276800041 := rfl
  have hBridge15 : (q11EdgeS000G039082P03LogP2 * (q11EdgeS000G039082P03LogY ^ 2)) = N3.frac (141190862863423459705407128271079875741905702299844376933400201765689) (58599805134557686946134483194338913654294174267154973874257994875902468921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58599805134557686946134483194338913654294174267154973874257994875902468921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58599805134557686946134483194338913654294174267154973874257994875902468921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (141190862863423459705407128271079875741905702299844376933400201765689 : Int) * 58599805134557686946134483194338913654294174267154973874257994875902468921 = (141190862863423459705407128271079875741905702299844376933400201765689 : Int) * 58599805134557686946134483194338913654294174267154973874257994875902468921 := rfl
  have hBridge19 : (q11EdgeS000G039082P03LogP2 * (q11EdgeS000G039082P03LogY ^ 2)) = q11EdgeS000G039082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P03LogY ^ 2) 2 q11EdgeS000G039082P03LogP2 q11EdgeS000G039082P03LogP3 q11EdgeS000G039082P03LogP2_exact hBridge19
theorem q11EdgeS000G039082P03LogP4_exact : (q11EdgeS000G039082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P03LogP4 := by
  have hBridge1 : q11EdgeS000G039082P03LogP4 = N3.frac (7352055719403943146600397242663499147259587912851845690804690470380716741684424694549390881) (227611864198789373975034219574747843707741590469333089205838395142688538872223667896909429334025761) := rfl
  have hBridge2 : q11EdgeS000G039082P03LogP3 = N3.frac (141190862863423459705407128271079875741905702299844376933400201765689) (58599805134557686946134483194338913654294174267154973874257994875902468921) := rfl
  have hBridge3 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt4 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge8 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge10 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge9.trans hBridge8
  have hInt11 : (58599805134557686946134483194338913654294174267154973874257994875902468921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (227611864198789373975034219574747843707741590469333089205838395142688538872223667896909429334025761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (141190862863423459705407128271079875741905702299844376933400201765689 : Int) * (52071752876216380953129 : Int) * (227611864198789373975034219574747843707741590469333089205838395142688538872223667896909429334025761 : Int) = (7352055719403943146600397242663499147259587912851845690804690470380716741684424694549390881 : Int) * 58599805134557686946134483194338913654294174267154973874257994875902468921 * 3884174421333720276800041 := rfl
  have hBridge15 : (q11EdgeS000G039082P03LogP3 * (q11EdgeS000G039082P03LogY ^ 2)) = N3.frac (7352055719403943146600397242663499147259587912851845690804690470380716741684424694549390881) (227611864198789373975034219574747843707741590469333089205838395142688538872223667896909429334025761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227611864198789373975034219574747843707741590469333089205838395142688538872223667896909429334025761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (227611864198789373975034219574747843707741590469333089205838395142688538872223667896909429334025761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7352055719403943146600397242663499147259587912851845690804690470380716741684424694549390881 : Int) * 227611864198789373975034219574747843707741590469333089205838395142688538872223667896909429334025761 = (7352055719403943146600397242663499147259587912851845690804690470380716741684424694549390881 : Int) * 227611864198789373975034219574747843707741590469333089205838395142688538872223667896909429334025761 := rfl
  have hBridge19 : (q11EdgeS000G039082P03LogP3 * (q11EdgeS000G039082P03LogY ^ 2)) = q11EdgeS000G039082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P03LogY ^ 2) 3 q11EdgeS000G039082P03LogP3 q11EdgeS000G039082P03LogP4 q11EdgeS000G039082P03LogP3_exact hBridge19
theorem q11EdgeS000G039082P03LogP5_exact : (q11EdgeS000G039082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P03LogP5 := by
  have hBridge1 : q11EdgeS000G039082P03LogP5 = N3.frac (382834428552975370373751865741227852952995545867720241573033997914480030163712093504875509232100545645997161016649) (884084180913022039883824340466212358464805490474194196558118796119302191917098592298801362885091575623524270905853339856201) := rfl
  have hBridge2 : q11EdgeS000G039082P03LogP4 = N3.frac (7352055719403943146600397242663499147259587912851845690804690470380716741684424694549390881) (227611864198789373975034219574747843707741590469333089205838395142688538872223667896909429334025761) := rfl
  have hBridge3 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt4 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge8 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge10 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge9.trans hBridge8
  have hInt11 : (227611864198789373975034219574747843707741590469333089205838395142688538872223667896909429334025761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (884084180913022039883824340466212358464805490474194196558118796119302191917098592298801362885091575623524270905853339856201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7352055719403943146600397242663499147259587912851845690804690470380716741684424694549390881 : Int) * (52071752876216380953129 : Int) * (884084180913022039883824340466212358464805490474194196558118796119302191917098592298801362885091575623524270905853339856201 : Int) = (382834428552975370373751865741227852952995545867720241573033997914480030163712093504875509232100545645997161016649 : Int) * 227611864198789373975034219574747843707741590469333089205838395142688538872223667896909429334025761 * 3884174421333720276800041 := rfl
  have hBridge15 : (q11EdgeS000G039082P03LogP4 * (q11EdgeS000G039082P03LogY ^ 2)) = N3.frac (382834428552975370373751865741227852952995545867720241573033997914480030163712093504875509232100545645997161016649) (884084180913022039883824340466212358464805490474194196558118796119302191917098592298801362885091575623524270905853339856201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (884084180913022039883824340466212358464805490474194196558118796119302191917098592298801362885091575623524270905853339856201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (884084180913022039883824340466212358464805490474194196558118796119302191917098592298801362885091575623524270905853339856201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (382834428552975370373751865741227852952995545867720241573033997914480030163712093504875509232100545645997161016649 : Int) * 884084180913022039883824340466212358464805490474194196558118796119302191917098592298801362885091575623524270905853339856201 = (382834428552975370373751865741227852952995545867720241573033997914480030163712093504875509232100545645997161016649 : Int) * 884084180913022039883824340466212358464805490474194196558118796119302191917098592298801362885091575623524270905853339856201 := rfl
  have hBridge19 : (q11EdgeS000G039082P03LogP4 * (q11EdgeS000G039082P03LogY ^ 2)) = q11EdgeS000G039082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P03LogY ^ 2) 4 q11EdgeS000G039082P03LogP4 q11EdgeS000G039082P03LogP5 q11EdgeS000G039082P03LogP4_exact hBridge19
theorem q11EdgeS000G039082P03LogP6_exact : (q11EdgeS000G039082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P03LogP6 := by
  have hBridge1 : q11EdgeS000G039082P03LogP6 = N3.frac (19934859756118049839157467772731481541449279833245382838144596788175002739454898542955742910579925072159253102006169486356934593257644721) (3433937161808133450694823554222005190149677380952639084903596175323346092103902480922173598942926400451994356991498982879695870246744009903370904241) := rfl
  have hBridge2 : q11EdgeS000G039082P03LogP5 = N3.frac (382834428552975370373751865741227852952995545867720241573033997914480030163712093504875509232100545645997161016649) (884084180913022039883824340466212358464805490474194196558118796119302191917098592298801362885091575623524270905853339856201) := rfl
  have hBridge3 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hInt4 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge8 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge10 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge9.trans hBridge8
  have hInt11 : (884084180913022039883824340466212358464805490474194196558118796119302191917098592298801362885091575623524270905853339856201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3433937161808133450694823554222005190149677380952639084903596175323346092103902480922173598942926400451994356991498982879695870246744009903370904241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382834428552975370373751865741227852952995545867720241573033997914480030163712093504875509232100545645997161016649 : Int) * (52071752876216380953129 : Int) * (3433937161808133450694823554222005190149677380952639084903596175323346092103902480922173598942926400451994356991498982879695870246744009903370904241 : Int) = (19934859756118049839157467772731481541449279833245382838144596788175002739454898542955742910579925072159253102006169486356934593257644721 : Int) * 884084180913022039883824340466212358464805490474194196558118796119302191917098592298801362885091575623524270905853339856201 * 3884174421333720276800041 := rfl
  have hBridge15 : (q11EdgeS000G039082P03LogP5 * (q11EdgeS000G039082P03LogY ^ 2)) = N3.frac (19934859756118049839157467772731481541449279833245382838144596788175002739454898542955742910579925072159253102006169486356934593257644721) (3433937161808133450694823554222005190149677380952639084903596175323346092103902480922173598942926400451994356991498982879695870246744009903370904241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3433937161808133450694823554222005190149677380952639084903596175323346092103902480922173598942926400451994356991498982879695870246744009903370904241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3433937161808133450694823554222005190149677380952639084903596175323346092103902480922173598942926400451994356991498982879695870246744009903370904241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19934859756118049839157467772731481541449279833245382838144596788175002739454898542955742910579925072159253102006169486356934593257644721 : Int) * 3433937161808133450694823554222005190149677380952639084903596175323346092103902480922173598942926400451994356991498982879695870246744009903370904241 = (19934859756118049839157467772731481541449279833245382838144596788175002739454898542955742910579925072159253102006169486356934593257644721 : Int) * 3433937161808133450694823554222005190149677380952639084903596175323346092103902480922173598942926400451994356991498982879695870246744009903370904241 := rfl
  have hBridge19 : (q11EdgeS000G039082P03LogP5 * (q11EdgeS000G039082P03LogY ^ 2)) = q11EdgeS000G039082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P03LogY ^ 2) 5 q11EdgeS000G039082P03LogP5 q11EdgeS000G039082P03LogP6 q11EdgeS000G039082P03LogP5_exact hBridge19
def q11EdgeS000G039082P03LogPositive : QI := ⟨((1268486157155 : Rat) / 1099511627776), ((158560769645 : Rat) / 137438953472)⟩
theorem q11EdgeS000G039082P03LogPositive_exact : logPos q11EdgeS000G039082P03LogArgument q11EdgeS000G039082P03LogK = q11EdgeS000G039082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082P03LogArgument q11EdgeS000G039082P03LogK q11EdgeS000G039082P03LogDown q11EdgeS000G039082P03LogUp q11EdgeS000G039082P03LogY q11EdgeS000G039082P03LogH0 q11EdgeS000G039082P03LogP6 q11EdgeS000G039082P03LogPositive
    q11EdgeS000G039082P03LogDown_exact q11EdgeS000G039082P03LogUp_exact q11EdgeS000G039082P03LogY_exact q11EdgeS000G039082P03LogH0_exact q11EdgeS000G039082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P03LogDown = N3.frac (871319268403) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082P03LogUp = N3.frac (217829817101) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G039082P03LogY = N3.frac (-228192359373) (1970830896179) := rfl
  have hBridge7 : q11EdgeS000G039082P03LogH0 = N3.frac (31082344403758227883904963782719288583397982701561350071419258740214592554365101215500291543579455939671862527391733146013892) (30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035) := rfl
  have hBridge8 : q11EdgeS000G039082P03LogP6 = N3.frac (19934859756118049839157467772731481541449279833245382838144596788175002739454898542955742910579925072159253102006169486356934593257644721) (3433937161808133450694823554222005190149677380952639084903596175323346092103902480922173598942926400451994356991498982879695870246744009903370904241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (871319268403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871319268402 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1970830896179 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1970830896178 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-228192359373 : Int) * 1 < (0 : Int) * 1970830896179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228192359372 rfl
  have hBridge16 : q11EdgeS000G039082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G039082P03LogY) = N3.frac (228192359373) (1970830896179) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-228192359373) (1970830896179))
  have hInt18 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-228192359373 : Int) * (31082344403758227883904963782719288583397982701561350071419258740214592554365101215500291543579455939671862527391733146013892 : Int) * (60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265 : Int) = (-7092753504337752949089670818084829387601648550117925003704362706600319551304451216416961645898756100565421061546826426404517925714409716 : Int) * 1970830896179 * 30942946331955771395933851916317432546268192166596796879534157864175576717098450730458047700978205146823349481704866894967035 := rfl
  have hBridge22 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogH0) = N3.frac (-7092753504337752949089670818084829387601648550117925003704362706600319551304451216416961645898756100565421061546826426404517925714409716) (60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7092753504337752949089670818084829387601648550117925003704362706600319551304451216416961645898756100565421061546826426404517925714409716 : Int) * (60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265 : Int) = (-14185507008675505898179341636169658775203297100235850007408725413200639102608902432833923291797512201130842123093652852809035851428819432 : Int) * 1 * 60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogH0)) = N3.frac (-14185507008675505898179341636169658775203297100235850007408725413200639102608902432833923291797512201130842123093652852809035851428819432) (60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3433937161808133450694823554222005190149677380952639084903596175323346092103902480922173598942926400451994356991498982879695870246744009903370904241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6767709454028695380684106815603632488025077975850615272455696920032426983802111602059068844357301364875642669257406794713357990101355798894660530398323621795139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228192359373 : Int) * (19934859756118049839157467772731481541449279833245382838144596788175002739454898542955742910579925072159253102006169486356934593257644721 : Int) * (6767709454028695380684106815603632488025077975850615272455696920032426983802111602059068844357301364875642669257406794713357990101355798894660530398323621795139 : Int) = (4548982681518445164308945733531808125737110058959971913494858522825411781936951694439410963885251265905577240940256854693908439255304046953988319933 : Int) * 1970830896179 * 3433937161808133450694823554222005190149677380952639084903596175323346092103902480922173598942926400451994356991498982879695870246744009903370904241 := rfl
  have hBridge32 : ((-q11EdgeS000G039082P03LogY) * q11EdgeS000G039082P03LogP6) = N3.frac (4548982681518445164308945733531808125737110058959971913494858522825411781936951694439410963885251265905577240940256854693908439255304046953988319933) (6767709454028695380684106815603632488025077975850615272455696920032426983802111602059068844357301364875642669257406794713357990101355798894660530398323621795139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1970830896179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-228192359373 : Int) * (-228192359373 : Int) * (3884174421333720276800041 : Int) = (52071752876216380953129 : Int) * 1970830896179 * 1970830896179 := rfl
  have hBridge37 : (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) = N3.frac (52071752876216380953129) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G039082P03LogY ^ 2) = (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogY) := pow_two q11EdgeS000G039082P03LogY
  have hBridge39 : (q11EdgeS000G039082P03LogY ^ 2) = N3.frac (52071752876216380953129) (3884174421333720276800041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3884174421333720276800041 - (52071752876216380953129 : Int) * 1) * (3884174421333720276800041 : Int) = (3832102668457503895846912 : Int) * 1 * 3884174421333720276800041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G039082P03LogY ^ 2)) = N3.frac (3832102668457503895846912) (3884174421333720276800041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6767709454028695380684106815603632488025077975850615272455696920032426983802111602059068844357301364875642669257406794713357990101355798894660530398323621795139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3884174421333720276800041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6676980651456742736956581449879037629691818952654568553482965297042781876735653042057855211144382235932938286476477388669124114570274062619300439253807527886848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3832102668457503895846912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4548982681518445164308945733531808125737110058959971913494858522825411781936951694439410963885251265905577240940256854693908439255304046953988319933 : Int) * 3884174421333720276800041 * (6676980651456742736956581449879037629691818952654568553482965297042781876735653042057855211144382235932938286476477388669124114570274062619300439253807527886848 : Int) = (4548982681518445164308945733531808125737110058959971913494858522825411781936951694439410963885251265905577240940256854693908439255304046953988319933 : Int) * 6767709454028695380684106815603632488025077975850615272455696920032426983802111602059068844357301364875642669257406794713357990101355798894660530398323621795139 * (3832102668457503895846912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G039082P03LogY) * q11EdgeS000G039082P03LogP6) / ((1 : Rat) - (q11EdgeS000G039082P03LogY ^ 2))) = N3.frac (4548982681518445164308945733531808125737110058959971913494858522825411781936951694439410963885251265905577240940256854693908439255304046953988319933) (6676980651456742736956581449879037629691818952654568553482965297042781876735653042057855211144382235932938286476477388669124114570274062619300439253807527886848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6676980651456742736956581449879037629691818952654568553482965297042781876735653042057855211144382235932938286476477388669124114570274062619300439253807527886848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3338490325728371368478290724939518814845909476327284276741482648521390938367826521028927605572191117966469143238238694334562057285137031309650219626903763943424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4548982681518445164308945733531808125737110058959971913494858522825411781936951694439410963885251265905577240940256854693908439255304046953988319933 : Int) * (3338490325728371368478290724939518814845909476327284276741482648521390938367826521028927605572191117966469143238238694334562057285137031309650219626903763943424 : Int) = (4548982681518445164308945733531808125737110058959971913494858522825411781936951694439410963885251265905577240940256854693908439255304046953988319933 : Int) * 1 * 6676980651456742736956581449879037629691818952654568553482965297042781876735653042057855211144382235932938286476477388669124114570274062619300439253807527886848 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G039082P03LogY) * q11EdgeS000G039082P03LogP6) / ((1 : Rat) - (q11EdgeS000G039082P03LogY ^ 2)))) = N3.frac (4548982681518445164308945733531808125737110058959971913494858522825411781936951694439410963885251265905577240940256854693908439255304046953988319933) (3338490325728371368478290724939518814845909476327284276741482648521390938367826521028927605572191117966469143238238694334562057285137031309650219626903763943424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G039082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G039082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G039082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G039082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((217829817101 : Int) * 1099511627776 - (871319268403 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G039082P03LogUp - q11EdgeS000G039082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871319268403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (871319268403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (871319268403 : Int) = (1 : Int) * 1099511627776 * (871319268403 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G039082P03LogUp - q11EdgeS000G039082P03LogDown) / q11EdgeS000G039082P03LogDown) = N3.frac (1) (871319268403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3338490325728371368478290724939518814845909476327284276741482648521390938367826521028927605572191117966469143238238694334562057285137031309650219626903763943424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14185507008675505898179341636169658775203297100235850007408725413200639102608902432833923291797512201130842123093652852809035851428819432 : Int) * 3338490325728371368478290724939518814845909476327284276741482648521390938367826521028927605572191117966469143238238694334562057285137031309650219626903763943424 - (4548982681518445164308945733531808125737110058959971913494858522825411781936951694439410963885251265905577240940256854693908439255304046953988319933 : Int) * 60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265) * (116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840 : Int) = (-27180159630843229403700900719597386576387773991630108919795538003565213278004897430613806027190277180256423665918780123605337477344045733153424117841875572594647 : Int) * 60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265 * 3338490325728371368478290724939518814845909476327284276741482648521390938367826521028927605572191117966469143238238694334562057285137031309650219626903763943424 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P03LogY) * q11EdgeS000G039082P03LogP6) / ((1 : Rat) - (q11EdgeS000G039082P03LogY ^ 2))))) = N3.frac (-27180159630843229403700900719597386576387773991630108919795538003565213278004897430613806027190277180256423665918780123605337477344045733153424117841875572594647) (116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G039082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11143413677262592115091340577400508739433940093179221123309315938782566341674225638962980861189526474840776444753489904566733551500300988754058617300189184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27180159630843229403700900719597386576387773991630108919795538003565213278004897430613806027190277180256423665918780123605337477344045733153424117841875572594647 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840) * (11143413677262592115091340577400508739433940093179221123309315938782566341674225638962980861189526474840776444753489904566733551500300988754058617300189184000000000000000000000 : Int) = (12855949528839679211600899535418095440671628310134532438930806756238471669644859212011957800668562772769536975783430583328515178087055972510954686932262209197164456179730757081 : Int) * 116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P03LogY) * q11EdgeS000G039082P03LogP6) / ((1 : Rat) - (q11EdgeS000G039082P03LogY ^ 2))))) + ((q11EdgeS000G039082P03LogK : Rat) * L2.lo)) = N3.frac (12855949528839679211600899535418095440671628310134532438930806756238471669644859212011957800668562772769536975783430583328515178087055972510954686932262209197164456179730757081) (11143413677262592115091340577400508739433940093179221123309315938782566341674225638962980861189526474840776444753489904566733551500300988754058617300189184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3338490325728371368478290724939518814845909476327284276741482648521390938367826521028927605572191117966469143238238694334562057285137031309650219626903763943424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14185507008675505898179341636169658775203297100235850007408725413200639102608902432833923291797512201130842123093652852809035851428819432 : Int) * 3338490325728371368478290724939518814845909476327284276741482648521390938367826521028927605572191117966469143238238694334562057285137031309650219626903763943424 + (4548982681518445164308945733531808125737110058959971913494858522825411781936951694439410963885251265905577240940256854693908439255304046953988319933 : Int) * 60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265) * (116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840 : Int) = (-27180159630524800615994609558095760375040547422828511215668339969620573181407118605878219408579518412784456077305389716739519497515472142405552834555096390199337 : Int) * 60983314649827093766039567208839362098602123049776152862643135047495212420363306405681111321681606664460772134030917987393790653712459265 * 3338490325728371368478290724939518814845909476327284276741482648521390938367826521028927605572191117966469143238238694334562057285137031309650219626903763943424 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P03LogY) * q11EdgeS000G039082P03LogP6) / ((1 : Rat) - (q11EdgeS000G039082P03LogY ^ 2))))) = N3.frac (-27180159630524800615994609558095760375040547422828511215668339969620573181407118605878219408579518412784456077305389716739519497515472142405552834555096390199337) (116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871319268403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27180159630524800615994609558095760375040547422828511215668339969620573181407118605878219408579518412784456077305389716739519497515472142405552834555096390199337 : Int) * 871319268403 + (1 : Int) * 116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840) * (116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840 : Int) = (-27180159630390696888878994807488469281739320382915040216211082315007709670291392093718458304988694639737898465094909249902747185754210333186396112107271905110057 : Int) * 116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840 * 871319268403 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P03LogY) * q11EdgeS000G039082P03LogP6) / ((1 : Rat) - (q11EdgeS000G039082P03LogY ^ 2))))) + ((q11EdgeS000G039082P03LogUp - q11EdgeS000G039082P03LogDown) / q11EdgeS000G039082P03LogDown)) = N3.frac (-27180159630390696888878994807488469281739320382915040216211082315007709670291392093718458304988694639737898465094909249902747185754210333186396112107271905110057) (116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G039082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11143413677262592115091340577400508739433940093179221123309315938782566341674225638962980861189526474840776444753489904566733551500300988754058617300189184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27180159630390696888878994807488469281739320382915040216211082315007709670291392093718458304988694639737898465094909249902747185754210333186396112107271905110057 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840) * (11143413677262592115091340577400508739433940093179221123309315938782566341674225638962980861189526474840776444753489904566733551500300988754058617300189184000000000000000000000 : Int) = (12855949528882836075295624594441943334428679201959334362742115555209687252214497380565486117918559949606556908836821491756730503596748365677539402751102546919586628284936604199 : Int) * 116847161400492997896740175372883158519606831671454949685951892698248682842873928236012466195026689128826420013338354301709672004979796095837757686941631738019840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P03LogY) * q11EdgeS000G039082P03LogP6) / ((1 : Rat) - (q11EdgeS000G039082P03LogY ^ 2))))) + ((q11EdgeS000G039082P03LogUp - q11EdgeS000G039082P03LogDown) / q11EdgeS000G039082P03LogDown)) + ((q11EdgeS000G039082P03LogK : Rat) * L2.hi)) = N3.frac (12855949528882836075295624594441943334428679201959334362742115555209687252214497380565486117918559949606556908836821491756730503596748365677539402751102546919586628284936604199) (11143413677262592115091340577400508739433940093179221123309315938782566341674225638962980861189526474840776444753489904566733551500300988754058617300189184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11143413677262592115091340577400508739433940093179221123309315938782566341674225638962980861189526474840776444753489904566733551500300988754058617300189184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268486157155 : Int) * 11143413677262592115091340577400508739433940093179221123309315938782566341674225638962980861189526474840776444753489904566733551500300988754058617300189184000000000000000000000 ≤ (12855949528839679211600899535418095440671628310134532438930806756238471669644859212011957800668562772769536975783430583328515178087055972510954686932262209197164456179730757081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1323074578555300209302112472034199199071090074850077986571620466494470351090381475597475153359305047662483206093403622199352120659810951938318417768917817745587135543148281856 rfl
  have hInt115 : (12855949528839679211600899535418095440671628310134532438930806756238471669644859212011957800668562772769536975783430583328515178087055972510954686932262209197164456179730757081 : Int) * 1099511627776 < ((1268486157155 : Int)+1) * 11143413677262592115091340577400508739433940093179221123309315938782566341674225638962980861189526474840776444753489904566733551500300988754058617300189184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9820339098707291905789228105366309540362850018329143136737695472288095990583844163365505707830221427178293238660086282367381430840490036815740199531271366254412864456851718143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P03LogY) * q11EdgeS000G039082P03LogP6) / ((1 : Rat) - (q11EdgeS000G039082P03LogY ^ 2))))) + ((q11EdgeS000G039082P03LogK : Rat) * L2.lo))) = N3.frac (1268486157155) 1099511627776 := root129_rdn_cert (1268486157155 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11143413677262592115091340577400508739433940093179221123309315938782566341674225638962980861189526474840776444753489904566733551500300988754058617300189184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268486157160 : Int)-1) * 11143413677262592115091340577400508739433940093179221123309315938782566341674225638962980861189526474840776444753489904566733551500300988754058617300189184000000000000000000000 < (12855949528882836075295624594441943334428679201959334362742115555209687252214497380565486117918559949606556908836821491756730503596748365677539402751102546919586628284936604199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4200893320199038941025425430276298588895783960681664927167156071923200566022854407400087544077508796791761069425834201723997990295147017497600406398139986614088823808326631423 rfl
  have hInt119 : (12855949528882836075295624594441943334428679201959334362742115555209687252214497380565486117918559949606556908836821491756730503596748365677539402751102546919586628284936604199 : Int) * 1099511627776 ≤ (1268486157160 : Int) * 11143413677262592115091340577400508739433940093179221123309315938782566341674225638962980861189526474840776444753489904566733551500300988754058617300189184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6942520357063553174065915147124210150538156132497556196142159866859365775651371231562893317112017678049015375327655702842735561205153971256458210902049197385911176191673368576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P03LogY) * q11EdgeS000G039082P03LogP6) / ((1 : Rat) - (q11EdgeS000G039082P03LogY ^ 2))))) + ((q11EdgeS000G039082P03LogUp - q11EdgeS000G039082P03LogDown) / q11EdgeS000G039082P03LogDown)) + ((q11EdgeS000G039082P03LogK : Rat) * L2.hi))) = N3.frac (1268486157160) 1099511627776 := root129_rup_cert (1268486157160 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G039082P03LogPositive.lo = N3.frac (1268486157155) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G039082P03LogPositive.hi = N3.frac (158560769645) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268486157155 : Int) * 1099511627776 = (1268486157155 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P03LogY) * q11EdgeS000G039082P03LogP6) / ((1 : Rat) - (q11EdgeS000G039082P03LogY ^ 2))))) + ((q11EdgeS000G039082P03LogK : Rat) * L2.lo))) = q11EdgeS000G039082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268486157160 : Int) * 137438953472 = (158560769645 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G039082P03LogY * q11EdgeS000G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P03LogY) * q11EdgeS000G039082P03LogP6) / ((1 : Rat) - (q11EdgeS000G039082P03LogY ^ 2))))) + ((q11EdgeS000G039082P03LogUp - q11EdgeS000G039082P03LogDown) / q11EdgeS000G039082P03LogDown)) + ((q11EdgeS000G039082P03LogK : Rat) * L2.hi))) = q11EdgeS000G039082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G039082P03LogValue : QI := ⟨((1268486157155 : Rat) / 1099511627776), ((158560769645 : Rat) / 137438953472)⟩
theorem q11EdgeS000G039082P03LogValue_exact : logI q11EdgeS000G039082P03LogArgument = q11EdgeS000G039082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082P03LogArgument q11EdgeS000G039082P03LogK q11EdgeS000G039082P03LogPositive q11EdgeS000G039082P03LogValue q11EdgeS000G039082P03LogK_exact q11EdgeS000G039082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P03LogArgument = N3.frac (4961978401862435871220125940695443232028561) (1565371370592609164853211406503177501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565371370592609164853211406503177501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565371370592609164853211406503177501562499 rfl
  have hInt7 : (0 : Int) * 1565371370592609164853211406503177501562500 < (4961978401862435871220125940695443232028561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4961978401862435871220125940695443232028560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P03LogPositive.lo = N3.frac (1268486157155) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G039082P03LogPositive.hi = N3.frac (158560769645) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G039082P03LogValue.lo = N3.frac (1268486157155) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G039082P03LogValue.hi = N3.frac (158560769645) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268486157155 : Int) * 1099511627776 = (1268486157155 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G039082P03LogPositive.lo = q11EdgeS000G039082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158560769645 : Int) * 137438953472 = (158560769645 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G039082P03LogPositive.hi = q11EdgeS000G039082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082P03AtanMagnitude : Rat := ((2225860054077306968919 : Rat) / 86749187462500000000)
def q11EdgeS000G039082P03AtanReduced : Rat := ((86749187462500000000 : Rat) / 2225860054077306968919)
def q11EdgeS000G039082P03AtanRatio : Rat := ((86749187462500000000 : Rat) / 2225860054077306968919)
def q11EdgeS000G039082P03AtanDown : Rat := ((21425816987 : Rat) / 549755813888)
def q11EdgeS000G039082P03AtanUp : Rat := ((42851633975 : Rat) / 1099511627776)
def q11EdgeS000G039082P03AtanIndex : Nat := 0
theorem q11EdgeS000G039082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082P03AtanArgument = q11EdgeS000G039082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082P03AtanArgument = N3.frac (2225860054077306968919) (86749187462500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (86749187462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86749187462499999999 rfl
  have hInt5 : (0 : Int) * 86749187462500000000 ≤ (2225860054077306968919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225860054077306968919 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082P03AtanMagnitude = N3.frac (2225860054077306968919) (86749187462500000000) := rfl
  have hInt8 : (86749187462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86749187462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2225860054077306968919 : Int) * 86749187462500000000 = (2225860054077306968919 : Int) * 86749187462500000000 := rfl
  have hBridge11 : q11EdgeS000G039082P03AtanArgument = q11EdgeS000G039082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082P03AtanMagnitude = q11EdgeS000G039082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G039082P03AtanMagnitude = N3.frac (2225860054077306968919) (86749187462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (86749187462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86749187462499999999 rfl
  have hInt5 : (1 : Int) * 86749187462500000000 < (2225860054077306968919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139110866614806968918 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (86749187462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2225860054077306968919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2225860054077306968919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 86749187462500000000 * (2225860054077306968919 : Int) = (86749187462500000000 : Int) * 1 * (2225860054077306968919 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082P03AtanMagnitude) = N3.frac (86749187462500000000) (2225860054077306968919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082P03AtanReduced = N3.frac (86749187462500000000) (2225860054077306968919) := rfl
  have hInt14 : (2225860054077306968919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2225860054077306968919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (86749187462500000000 : Int) * 2225860054077306968919 = (86749187462500000000 : Int) * 2225860054077306968919 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082P03AtanMagnitude) = q11EdgeS000G039082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082P03AtanIndex_exact : atIdx q11EdgeS000G039082P03AtanReduced = q11EdgeS000G039082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G039082P03AtanReduced = N3.frac (86749187462500000000) (2225860054077306968919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2225860054077306968919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2225860054077306968918 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (86749187462500000000 : Int) * 8 < (1 : Int) * 2225860054077306968919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1531866554377306968918 rfl
  have hBridge13 : q11EdgeS000G039082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082P03AtanIndex]
theorem q11EdgeS000G039082P03AtanRatio_exact : (q11EdgeS000G039082P03AtanReduced - (q11EdgeS000G039082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082P03AtanReduced * ((q11EdgeS000G039082P03AtanIndex : Rat) / 4)) = q11EdgeS000G039082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G039082P03AtanReduced = N3.frac (86749187462500000000) (2225860054077306968919) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2225860054077306968919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2225860054077306968919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((86749187462500000000 : Int) * 1 - (0 : Int) * 2225860054077306968919) * (2225860054077306968919 : Int) = (86749187462500000000 : Int) * 2225860054077306968919 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082P03AtanReduced - ((q11EdgeS000G039082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (86749187462500000000) (2225860054077306968919) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2225860054077306968919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86749187462500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2225860054077306968919 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082P03AtanReduced * ((q11EdgeS000G039082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082P03AtanReduced * ((q11EdgeS000G039082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2225860054077306968919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2225860054077306968919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (86749187462500000000 : Int) * 1 * (2225860054077306968919 : Int) = (86749187462500000000 : Int) * 2225860054077306968919 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P03AtanReduced - ((q11EdgeS000G039082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P03AtanReduced * ((q11EdgeS000G039082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (86749187462500000000) (2225860054077306968919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082P03AtanRatio = N3.frac (86749187462500000000) (2225860054077306968919) := rfl
  have hInt35 : (2225860054077306968919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2225860054077306968919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (86749187462500000000 : Int) * 2225860054077306968919 = (86749187462500000000 : Int) * 2225860054077306968919 := rfl
  have hBridge38 : ((q11EdgeS000G039082P03AtanReduced - ((q11EdgeS000G039082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P03AtanReduced * ((q11EdgeS000G039082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082P03AtanDown_exact : rdn q11EdgeS000G039082P03AtanRatio = q11EdgeS000G039082P03AtanDown := by
  have hBridge1 : q11EdgeS000G039082P03AtanRatio = N3.frac (86749187462500000000) (2225860054077306968919) := rfl
  have hInt2 : 0 < (2225860054077306968919 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42851633974 : Int) * 2225860054077306968919 ≤ (86749187462500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 470141426643617545894 rfl
  have hInt4 : (86749187462500000000 : Int) * 1099511627776 < ((42851633974 : Int)+1) * 2225860054077306968919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1755718627433689423024 rfl
  have hBridge5 : (rdn q11EdgeS000G039082P03AtanRatio) = N3.frac (42851633974) 1099511627776 := root129_rdn_cert (42851633974 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42851633974 : Int) * 549755813888 = (21425816987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082P03AtanRatio) = q11EdgeS000G039082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082P03AtanUp_exact : rup q11EdgeS000G039082P03AtanRatio = q11EdgeS000G039082P03AtanUp := by
  have hBridge1 : q11EdgeS000G039082P03AtanRatio = N3.frac (86749187462500000000) (2225860054077306968919) := rfl
  have hInt2 : 0 < (2225860054077306968919 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42851633975 : Int)-1) * 2225860054077306968919 < (86749187462500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470141426643617545893 rfl
  have hInt4 : (86749187462500000000 : Int) * 1099511627776 ≤ (42851633975 : Int) * 2225860054077306968919 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1755718627433689423025 rfl
  have hBridge5 : (rup q11EdgeS000G039082P03AtanRatio) = N3.frac (42851633975) 1099511627776 := root129_rup_cert (42851633975 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P03AtanUp = N3.frac (42851633975) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42851633975 : Int) * 1099511627776 = (42851633975 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082P03AtanRatio) = q11EdgeS000G039082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082P03AtanH0 : Rat := ((8733368918563777390518166836665365042235181380505023344735367470948937071348797205984979774191618942045831170311305909597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G039082P03AtanH1 : Rat := ((9628199598349165821181369505142316210110466591228998163639376392228410551739973370325567876344027 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G039082P03AtanH2 : Rat := ((19110908616889694421200304059254646966168262932090955869241426394043003437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G039082P03AtanH3 : Rat := ((9032371363960887490410341537978116333171279289935 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G039082P03AtanH4 : Rat := ((3320414413238186470618463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G039082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P03AtanP1 : Rat := ((459065633560417758169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G039082P03AtanP2 : Rat := ((210741255916227755110653875625167766232561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G039082P03AtanP3 : Rat := ((96744068164501231566333173044099088842314513582686294711540809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G039082P03AtanP4 : Rat := ((44411876945148999795177022474831858387230702106228442969398787583960037711536618721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G039082P03AtanP5 : Rat := ((20387966427432136383967708814349660752946219682022103384931864552357093366299945473419564364773336081849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G039082P03AtanP6 : Rat := ((9359414725017660692534821194108548063911730850136340606417400274287532695485706325707673966339646069586624558234014872374481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G039082P03AtanH6_exact : hsum (-q11EdgeS000G039082P03AtanDown ^ 2) 6 0 = q11EdgeS000G039082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21425816987 : Int) * (21425816987 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03AtanDown ^ 2) = (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) := pow_two q11EdgeS000G039082P03AtanDown
  have hBridge8 : (q11EdgeS000G039082P03AtanDown ^ 2) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P03AtanDown ^ 2)) = N3.frac (-459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082P03AtanH5_exact : hsum (-q11EdgeS000G039082P03AtanDown ^ 2) 5 1 = q11EdgeS000G039082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21425816987 : Int) * (21425816987 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03AtanDown ^ 2) = (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) := pow_two q11EdgeS000G039082P03AtanDown
  have hBridge8 : (q11EdgeS000G039082P03AtanDown ^ 2) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P03AtanDown ^ 2)) = N3.frac (-459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-459065633560417758169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH6)) = q11EdgeS000G039082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P03AtanDown ^ 2) 5 0 q11EdgeS000G039082P03AtanH6 q11EdgeS000G039082P03AtanH5 q11EdgeS000G039082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0ff96ae8dbb0b896 : q11EdgeS000G039082P03AtanH4 = N3.frac (3320414413238186470618463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanH4_exact : hsum (-q11EdgeS000G039082P03AtanDown ^ 2) 4 2 = q11EdgeS000G039082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21425816987 : Int) * (21425816987 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03AtanDown ^ 2) = (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) := pow_two q11EdgeS000G039082P03AtanDown
  have hBridge8 : (q11EdgeS000G039082P03AtanDown ^ 2) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P03AtanDown ^ 2)) = N3.frac (-459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P03AtanH4 = N3.frac (3320414413238186470618463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0ff96ae8dbb0b896
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-459065633560417758169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-459065633560417758169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH5) = N3.frac (-459065633560417758169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-459065633560417758169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320414413238186470618463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH5)) = N3.frac (3320414413238186470618463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320414413238186470618463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320414413238186470618463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH5)) = q11EdgeS000G039082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P03AtanDown ^ 2) 4 1 q11EdgeS000G039082P03AtanH5 q11EdgeS000G039082P03AtanH4 q11EdgeS000G039082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a061aeffdccf719d : q11EdgeS000G039082P03AtanH3 = N3.frac (9032371363960887490410341537978116333171279289935) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanH3_exact : hsum (-q11EdgeS000G039082P03AtanDown ^ 2) 3 3 = q11EdgeS000G039082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21425816987 : Int) * (21425816987 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03AtanDown ^ 2) = (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) := pow_two q11EdgeS000G039082P03AtanDown
  have hBridge8 : (q11EdgeS000G039082P03AtanDown ^ 2) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P03AtanDown ^ 2)) = N3.frac (-459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P03AtanH3 = N3.frac (9032371363960887490410341537978116333171279289935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a061aeffdccf719d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P03AtanH4 = N3.frac (3320414413238186470618463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0ff96ae8dbb0b896
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-459065633560417758169 : Int) * (3320414413238186470618463 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1524288146296330853565480636269264421400474247 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH4) = N3.frac (-1524288146296330853565480636269264421400474247) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1524288146296330853565480636269264421400474247 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9032371363960887490410341537978116333171279289935 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH4)) = N3.frac (9032371363960887490410341537978116333171279289935) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9032371363960887490410341537978116333171279289935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9032371363960887490410341537978116333171279289935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH4)) = q11EdgeS000G039082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P03AtanDown ^ 2) 3 2 q11EdgeS000G039082P03AtanH4 q11EdgeS000G039082P03AtanH3 q11EdgeS000G039082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5b97e9148fb6ef99 : q11EdgeS000G039082P03AtanH2 = N3.frac (19110908616889694421200304059254646966168262932090955869241426394043003437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanH2_exact : hsum (-q11EdgeS000G039082P03AtanDown ^ 2) 2 4 = q11EdgeS000G039082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21425816987 : Int) * (21425816987 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03AtanDown ^ 2) = (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) := pow_two q11EdgeS000G039082P03AtanDown
  have hBridge8 : (q11EdgeS000G039082P03AtanDown ^ 2) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P03AtanDown ^ 2)) = N3.frac (-459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P03AtanH2 = N3.frac (19110908616889694421200304059254646966168262932090955869241426394043003437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5b97e9148fb6ef99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P03AtanH3 = N3.frac (9032371363960887490410341537978116333171279289935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a061aeffdccf719d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-459065633560417758169 : Int) * (9032371363960887490410341537978116333171279289935 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4146451282749679513767838195453517605242227753071132333818150865729015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH3) = N3.frac (-4146451282749679513767838195453517605242227753071132333818150865729015) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4146451282749679513767838195453517605242227753071132333818150865729015 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19110908616889694421200304059254646966168262932090955869241426394043003437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH3)) = N3.frac (19110908616889694421200304059254646966168262932090955869241426394043003437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19110908616889694421200304059254646966168262932090955869241426394043003437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19110908616889694421200304059254646966168262932090955869241426394043003437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH3)) = q11EdgeS000G039082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P03AtanDown ^ 2) 2 3 q11EdgeS000G039082P03AtanH3 q11EdgeS000G039082P03AtanH2 q11EdgeS000G039082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_85527b499cddcb6d : q11EdgeS000G039082P03AtanH1 = N3.frac (9628199598349165821181369505142316210110466591228998163639376392228410551739973370325567876344027) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanH1_exact : hsum (-q11EdgeS000G039082P03AtanDown ^ 2) 1 5 = q11EdgeS000G039082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21425816987 : Int) * (21425816987 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03AtanDown ^ 2) = (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) := pow_two q11EdgeS000G039082P03AtanDown
  have hBridge8 : (q11EdgeS000G039082P03AtanDown ^ 2) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P03AtanDown ^ 2)) = N3.frac (-459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P03AtanH1 = N3.frac (9628199598349165821181369505142316210110466591228998163639376392228410551739973370325567876344027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_85527b499cddcb6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P03AtanH2 = N3.frac (19110908616889694421200304059254646966168262932090955869241426394043003437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5b97e9148fb6ef99
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-459065633560417758169 : Int) * (19110908616889694421200304059254646966168262932090955869241426394043003437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-8773161372127714624294833239842744444704202997306325770127736813244851684400986223343101826853 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH2) = N3.frac (-8773161372127714624294833239842744444704202997306325770127736813244851684400986223343101826853) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-8773161372127714624294833239842744444704202997306325770127736813244851684400986223343101826853 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9628199598349165821181369505142316210110466591228998163639376392228410551739973370325567876344027 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH2)) = N3.frac (9628199598349165821181369505142316210110466591228998163639376392228410551739973370325567876344027) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9628199598349165821181369505142316210110466591228998163639376392228410551739973370325567876344027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9628199598349165821181369505142316210110466591228998163639376392228410551739973370325567876344027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH2)) = q11EdgeS000G039082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P03AtanDown ^ 2) 1 4 q11EdgeS000G039082P03AtanH2 q11EdgeS000G039082P03AtanH1 q11EdgeS000G039082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_34ef957d7d56b114 : q11EdgeS000G039082P03AtanH0 = N3.frac (8733368918563777390518166836665365042235181380505023344735367470948937071348797205984979774191618942045831170311305909597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanH0_exact : hsum (-q11EdgeS000G039082P03AtanDown ^ 2) 0 6 = q11EdgeS000G039082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21425816987 : Int) * (21425816987 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P03AtanDown ^ 2) = (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) := pow_two q11EdgeS000G039082P03AtanDown
  have hBridge8 : (q11EdgeS000G039082P03AtanDown ^ 2) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P03AtanDown ^ 2)) = N3.frac (-459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P03AtanH0 = N3.frac (8733368918563777390518166836665365042235181380505023344735367470948937071348797205984979774191618942045831170311305909597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_34ef957d7d56b114
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P03AtanH1 = N3.frac (9628199598349165821181369505142316210110466591228998163639376392228410551739973370325567876344027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_85527b499cddcb6d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-459065633560417758169 : Int) * (9628199598349165821181369505142316210110466591228998163639376392228410551739973370325567876344027 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4419975548662319596833095942482755179301600113394108348846074376594188698424219202247910491659950459446652819133606563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH1) = N3.frac (-4419975548662319596833095942482755179301600113394108348846074376594188698424219202247910491659950459446652819133606563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4419975548662319596833095942482755179301600113394108348846074376594188698424219202247910491659950459446652819133606563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733368918563777390518166836665365042235181380505023344735367470948937071348797205984979774191618942045831170311305909597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH1)) = N3.frac (8733368918563777390518166836665365042235181380505023344735367470948937071348797205984979774191618942045831170311305909597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733368918563777390518166836665365042235181380505023344735367470948937071348797205984979774191618942045831170311305909597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733368918563777390518166836665365042235181380505023344735367470948937071348797205984979774191618942045831170311305909597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P03AtanDown ^ 2)) * q11EdgeS000G039082P03AtanH1)) = q11EdgeS000G039082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P03AtanDown ^ 2) 0 5 q11EdgeS000G039082P03AtanH1 q11EdgeS000G039082P03AtanH0 q11EdgeS000G039082P03AtanH1_exact hBridge33
theorem q11EdgeS000G039082P03AtanP0_exact : (q11EdgeS000G039082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G039082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8d709b87800039cd : q11EdgeS000G039082P03AtanP1 = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanP1_exact : (q11EdgeS000G039082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G039082P03AtanP1 = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8d709b87800039cd
  have hBridge2 : q11EdgeS000G039082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21425816987 : Int) * (21425816987 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P03AtanDown ^ 2) = (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) := pow_two q11EdgeS000G039082P03AtanDown
  have hBridge10 : (q11EdgeS000G039082P03AtanDown ^ 2) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (459065633560417758169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P03AtanP0 * (q11EdgeS000G039082P03AtanDown ^ 2)) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (459065633560417758169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (459065633560417758169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P03AtanP0 * (q11EdgeS000G039082P03AtanDown ^ 2)) = q11EdgeS000G039082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P03AtanDown ^ 2) 0 q11EdgeS000G039082P03AtanP0 q11EdgeS000G039082P03AtanP1 q11EdgeS000G039082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c19e4b9b3e9f8447 : q11EdgeS000G039082P03AtanP2 = N3.frac (210741255916227755110653875625167766232561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanP2_exact : (q11EdgeS000G039082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G039082P03AtanP2 = N3.frac (210741255916227755110653875625167766232561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c19e4b9b3e9f8447
  have hBridge2 : q11EdgeS000G039082P03AtanP1 = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8d709b87800039cd
  have hBridge3 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21425816987 : Int) * (21425816987 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P03AtanDown ^ 2) = (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) := pow_two q11EdgeS000G039082P03AtanDown
  have hBridge10 : (q11EdgeS000G039082P03AtanDown ^ 2) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (459065633560417758169 : Int) * (459065633560417758169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (210741255916227755110653875625167766232561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P03AtanP1 * (q11EdgeS000G039082P03AtanDown ^ 2)) = N3.frac (210741255916227755110653875625167766232561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210741255916227755110653875625167766232561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (210741255916227755110653875625167766232561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P03AtanP1 * (q11EdgeS000G039082P03AtanDown ^ 2)) = q11EdgeS000G039082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P03AtanDown ^ 2) 1 q11EdgeS000G039082P03AtanP1 q11EdgeS000G039082P03AtanP2 q11EdgeS000G039082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2c97655e1fbbd55d : q11EdgeS000G039082P03AtanP3 = N3.frac (96744068164501231566333173044099088842314513582686294711540809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanP3_exact : (q11EdgeS000G039082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G039082P03AtanP3 = N3.frac (96744068164501231566333173044099088842314513582686294711540809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2c97655e1fbbd55d
  have hBridge2 : q11EdgeS000G039082P03AtanP2 = N3.frac (210741255916227755110653875625167766232561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c19e4b9b3e9f8447
  have hBridge3 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21425816987 : Int) * (21425816987 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P03AtanDown ^ 2) = (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) := pow_two q11EdgeS000G039082P03AtanDown
  have hBridge10 : (q11EdgeS000G039082P03AtanDown ^ 2) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (210741255916227755110653875625167766232561 : Int) * (459065633560417758169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (96744068164501231566333173044099088842314513582686294711540809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P03AtanP2 * (q11EdgeS000G039082P03AtanDown ^ 2)) = N3.frac (96744068164501231566333173044099088842314513582686294711540809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96744068164501231566333173044099088842314513582686294711540809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (96744068164501231566333173044099088842314513582686294711540809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P03AtanP2 * (q11EdgeS000G039082P03AtanDown ^ 2)) = q11EdgeS000G039082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P03AtanDown ^ 2) 2 q11EdgeS000G039082P03AtanP2 q11EdgeS000G039082P03AtanP3 q11EdgeS000G039082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7259b5e201107868 : q11EdgeS000G039082P03AtanP4 = N3.frac (44411876945148999795177022474831858387230702106228442969398787583960037711536618721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanP4_exact : (q11EdgeS000G039082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G039082P03AtanP4 = N3.frac (44411876945148999795177022474831858387230702106228442969398787583960037711536618721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7259b5e201107868
  have hBridge2 : q11EdgeS000G039082P03AtanP3 = N3.frac (96744068164501231566333173044099088842314513582686294711540809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2c97655e1fbbd55d
  have hBridge3 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21425816987 : Int) * (21425816987 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P03AtanDown ^ 2) = (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) := pow_two q11EdgeS000G039082P03AtanDown
  have hBridge10 : (q11EdgeS000G039082P03AtanDown ^ 2) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96744068164501231566333173044099088842314513582686294711540809 : Int) * (459065633560417758169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (44411876945148999795177022474831858387230702106228442969398787583960037711536618721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P03AtanP3 * (q11EdgeS000G039082P03AtanDown ^ 2)) = N3.frac (44411876945148999795177022474831858387230702106228442969398787583960037711536618721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44411876945148999795177022474831858387230702106228442969398787583960037711536618721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (44411876945148999795177022474831858387230702106228442969398787583960037711536618721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P03AtanP3 * (q11EdgeS000G039082P03AtanDown ^ 2)) = q11EdgeS000G039082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P03AtanDown ^ 2) 3 q11EdgeS000G039082P03AtanP3 q11EdgeS000G039082P03AtanP4 q11EdgeS000G039082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_177f8a85f5d9192c : q11EdgeS000G039082P03AtanP5 = N3.frac (20387966427432136383967708814349660752946219682022103384931864552357093366299945473419564364773336081849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanP5_exact : (q11EdgeS000G039082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G039082P03AtanP5 = N3.frac (20387966427432136383967708814349660752946219682022103384931864552357093366299945473419564364773336081849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_177f8a85f5d9192c
  have hBridge2 : q11EdgeS000G039082P03AtanP4 = N3.frac (44411876945148999795177022474831858387230702106228442969398787583960037711536618721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7259b5e201107868
  have hBridge3 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21425816987 : Int) * (21425816987 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P03AtanDown ^ 2) = (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) := pow_two q11EdgeS000G039082P03AtanDown
  have hBridge10 : (q11EdgeS000G039082P03AtanDown ^ 2) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44411876945148999795177022474831858387230702106228442969398787583960037711536618721 : Int) * (459065633560417758169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (20387966427432136383967708814349660752946219682022103384931864552357093366299945473419564364773336081849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P03AtanP4 * (q11EdgeS000G039082P03AtanDown ^ 2)) = N3.frac (20387966427432136383967708814349660752946219682022103384931864552357093366299945473419564364773336081849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20387966427432136383967708814349660752946219682022103384931864552357093366299945473419564364773336081849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (20387966427432136383967708814349660752946219682022103384931864552357093366299945473419564364773336081849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P03AtanP4 * (q11EdgeS000G039082P03AtanDown ^ 2)) = q11EdgeS000G039082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P03AtanDown ^ 2) 4 q11EdgeS000G039082P03AtanP4 q11EdgeS000G039082P03AtanP5 q11EdgeS000G039082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_20b821df380f0852 : q11EdgeS000G039082P03AtanP6 = N3.frac (9359414725017660692534821194108548063911730850136340606417400274287532695485706325707673966339646069586624558234014872374481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanP6_exact : (q11EdgeS000G039082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G039082P03AtanP6 = N3.frac (9359414725017660692534821194108548063911730850136340606417400274287532695485706325707673966339646069586624558234014872374481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_20b821df380f0852
  have hBridge2 : q11EdgeS000G039082P03AtanP5 = N3.frac (20387966427432136383967708814349660752946219682022103384931864552357093366299945473419564364773336081849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_177f8a85f5d9192c
  have hBridge3 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21425816987 : Int) * (21425816987 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459065633560417758169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P03AtanDown ^ 2) = (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanDown) := pow_two q11EdgeS000G039082P03AtanDown
  have hBridge10 : (q11EdgeS000G039082P03AtanDown ^ 2) = N3.frac (459065633560417758169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20387966427432136383967708814349660752946219682022103384931864552357093366299945473419564364773336081849 : Int) * (459065633560417758169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9359414725017660692534821194108548063911730850136340606417400274287532695485706325707673966339646069586624558234014872374481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P03AtanP5 * (q11EdgeS000G039082P03AtanDown ^ 2)) = N3.frac (9359414725017660692534821194108548063911730850136340606417400274287532695485706325707673966339646069586624558234014872374481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9359414725017660692534821194108548063911730850136340606417400274287532695485706325707673966339646069586624558234014872374481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9359414725017660692534821194108548063911730850136340606417400274287532695485706325707673966339646069586624558234014872374481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P03AtanP5 * (q11EdgeS000G039082P03AtanDown ^ 2)) = q11EdgeS000G039082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P03AtanDown ^ 2) 5 q11EdgeS000G039082P03AtanP5 q11EdgeS000G039082P03AtanP6 q11EdgeS000G039082P03AtanP5_exact hBridge19
def q11EdgeS000G039082P03AtanSeries : QI := ⟨((735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853 : Rat) / (45045 * 2 ^ 507)), ((735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G039082P03AtanShifted : QI := ⟨((735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853 : Rat) / (45045 * 2 ^ 507)), ((735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G039082P03AtanPositive : QI := ⟨((551440486469506742667238455816243073113760432812799240671846088705537863580480390453441918284276743837849528408051325702330866238673315659438713071176215900052274651663721 : Rat) / (859165191650390625 * 2 ^ 507)), ((551440486469834147198903654972399390430718620435866611587650503380176823002945284395145141409008170413295303459891817090509405920605129323120249202532833241842584509149847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G039082P03AtanValue : QI := ⟨((1684278868531 : Rat) / 1099511627776), ((1684278868533 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ef6e05d2302a0f33 : q11EdgeS000G039082P03AtanSeries.lo = N3.frac (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8816df77b474fbe7 : q11EdgeS000G039082P03AtanSeries.hi = N3.frac (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanSeries_exact : atser q11EdgeS000G039082P03AtanRatio = q11EdgeS000G039082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082P03AtanRatio q11EdgeS000G039082P03AtanDown q11EdgeS000G039082P03AtanUp q11EdgeS000G039082P03AtanH0 q11EdgeS000G039082P03AtanP6 q11EdgeS000G039082P03AtanSeries
    q11EdgeS000G039082P03AtanDown_exact q11EdgeS000G039082P03AtanUp_exact q11EdgeS000G039082P03AtanH0_exact q11EdgeS000G039082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P03AtanDown = N3.frac (21425816987) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G039082P03AtanUp = N3.frac (42851633975) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082P03AtanH0 = N3.frac (8733368918563777390518166836665365042235181380505023344735367470948937071348797205984979774191618942045831170311305909597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_34ef957d7d56b114
  have hBridge7 : q11EdgeS000G039082P03AtanP6 = N3.frac (9359414725017660692534821194108548063911730850136340606417400274287532695485706325707673966339646069586624558234014872374481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_20b821df380f0852
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (21425816987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21425816987 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21425816987 : Int) * (8733368918563777390518166836665365042235181380505023344735367470948937071348797205984979774191618942045831170311305909597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (187119564129101601256650671741124832756478521671450639818462593378744964912899090178011117712726213321516538021390068235996888924239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanH0) = N3.frac (187119564129101601256650671741124832756478521671450639818462593378744964912899090178011117712726213321516538021390068235996888924239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21425816987 : Int) * (9359414725017660692534821194108548063911730850136340606417400274287532695485706325707673966339646069586624558234014872374481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (200533107003661328341114756029738553429665924517423157830995816009208277349255544809040835664257654969316884527801726573731792035108747 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanP6) = N3.frac (200533107003661328341114756029738553429665924517423157830995816009208277349255544809040835664257654969316884527801726573731792035108747) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (200533107003661328341114756029738553429665924517423157830995816009208277349255544809040835664257654969316884527801726573731792035108747 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (200533107003661328341114756029738553429665924517423157830995816009208277349255544809040835664257654969316884527801726573731792035108747 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanP6) / (13 : Rat)) = N3.frac (200533107003661328341114756029738553429665924517423157830995816009208277349255544809040835664257654969316884527801726573731792035108747) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((187119564129101601256650671741124832756478521671450639818462593378744964912899090178011117712726213321516538021390068235996888924239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (200533107003661328341114756029738553429665924517423157830995816009208277349255544809040835664257654969316884527801726573731792035108747 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanH0) - ((q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanP6) / (13 : Rat))) = N3.frac (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((187119564129101601256650671741124832756478521671450639818462593378744964912899090178011117712726213321516538021390068235996888924239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (200533107003661328341114756029738553429665924517423157830995816009208277349255544809040835664257654969316884527801726573731792035108747 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (735194435399795535187582252543066164001775097142894254196758653645044129471457303979213207171380252272841339230226435673231346475277446796157747991687358563 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanH0) + ((q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanP6) / (13 : Rat))) = N3.frac (735194435399795535187582252543066164001775097142894254196758653645044129471457303979213207171380252272841339230226435673231346475277446796157747991687358563) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42851633975 : Int) * 549755813888 - (21425816987 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G039082P03AtanUp - q11EdgeS000G039082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((735194435399795535187582252543066164001775097142894254196758653645044129471457303979213207171380252272841339230226435673231346475277446796157747991687358563 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanH0) + ((q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P03AtanUp - q11EdgeS000G039082P03AtanDown)) = N3.frac (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082P03AtanSeries.lo = N3.frac (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef6e05d2302a0f33
  have hBridge52 : q11EdgeS000G039082P03AtanSeries.hi = N3.frac (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8816df77b474fbe7
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanH0) - ((q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanP6) / (13 : Rat))) = q11EdgeS000G039082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanH0) + ((q11EdgeS000G039082P03AtanDown * q11EdgeS000G039082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P03AtanUp - q11EdgeS000G039082P03AtanDown)) = q11EdgeS000G039082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_de6f08dcc7f8df9b : q11EdgeS000G039082P03AtanShifted.lo = N3.frac (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c3641fc1e3084e5c : q11EdgeS000G039082P03AtanShifted.hi = N3.frac (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanShifted_exact : atanS q11EdgeS000G039082P03AtanReduced = q11EdgeS000G039082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082P03AtanReduced q11EdgeS000G039082P03AtanRatio q11EdgeS000G039082P03AtanIndex q11EdgeS000G039082P03AtanSeries q11EdgeS000G039082P03AtanShifted
    q11EdgeS000G039082P03AtanIndex_exact q11EdgeS000G039082P03AtanRatio_exact q11EdgeS000G039082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P03AtanSeries.lo = N3.frac (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef6e05d2302a0f33
  have hBridge5 : q11EdgeS000G039082P03AtanSeries.hi = N3.frac (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8816df77b474fbe7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082P03AtanSeries.lo) = N3.frac (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082P03AtanSeries.hi) = N3.frac (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082P03AtanShifted.lo = N3.frac (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de6f08dcc7f8df9b
  have hBridge17 : q11EdgeS000G039082P03AtanShifted.hi = N3.frac (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3641fc1e3084e5c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082P03AtanSeries.lo) = q11EdgeS000G039082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082P03AtanSeries.hi) = q11EdgeS000G039082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2d848bbe1e2beece : q11EdgeS000G039082P03AtanPositive.lo = N3.frac (551440486469506742667238455816243073113760432812799240671846088705537863580480390453441918284276743837849528408051325702330866238673315659438713071176215900052274651663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9e945c17332ab6e : q11EdgeS000G039082P03AtanPositive.hi = N3.frac (551440486469834147198903654972399390430718620435866611587650503380176823002945284395145141409008170413295303459891817090509405920605129323120249202532833241842584509149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P03AtanPositive_exact : atanP q11EdgeS000G039082P03AtanMagnitude = q11EdgeS000G039082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082P03AtanMagnitude q11EdgeS000G039082P03AtanReduced q11EdgeS000G039082P03AtanShifted q11EdgeS000G039082P03AtanPositive
    q11EdgeS000G039082P03AtanReduced_exact q11EdgeS000G039082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P03AtanMagnitude = N3.frac (2225860054077306968919) (86749187462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (86749187462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86749187462499999999 rfl
  have hInt7 : (1 : Int) * 86749187462500000000 < (2225860054077306968919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139110866614806968918 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082P03AtanShifted.lo = N3.frac (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de6f08dcc7f8df9b
  have hBridge24 : q11EdgeS000G039082P03AtanShifted.hi = N3.frac (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3641fc1e3084e5c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (735194435416960960413288291369065193202951021977177164760277162616046415268127820333599967713167262577100982277210615862728875934301550075512428266543540323 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (551440486469506742667238455816243073113760432812799240671846088705537863580480390453441918284276743837849528408051325702330866238673315659438713071176215900052274651663721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P03AtanShifted.hi) = N3.frac (551440486469506742667238455816243073113760432812799240671846088705537863580480390453441918284276743837849528408051325702330866238673315659438713071176215900052274651663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (735194435399795533797887821007693158597849837856806078929173796739301645702656299035399845141039326746188348076920886735865336697611481640196429188383741853 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (551440486469834147198903654972399390430718620435866611587650503380176823002945284395145141409008170413295303459891817090509405920605129323120249202532833241842584509149847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P03AtanShifted.lo) = N3.frac (551440486469834147198903654972399390430718620435866611587650503380176823002945284395145141409008170413295303459891817090509405920605129323120249202532833241842584509149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082P03AtanPositive.lo = N3.frac (551440486469506742667238455816243073113760432812799240671846088705537863580480390453441918284276743837849528408051325702330866238673315659438713071176215900052274651663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d848bbe1e2beece
  have hBridge46 : q11EdgeS000G039082P03AtanPositive.hi = N3.frac (551440486469834147198903654972399390430718620435866611587650503380176823002945284395145141409008170413295303459891817090509405920605129323120249202532833241842584509149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9e945c17332ab6e
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (551440486469506742667238455816243073113760432812799240671846088705537863580480390453441918284276743837849528408051325702330866238673315659438713071176215900052274651663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (551440486469506742667238455816243073113760432812799240671846088705537863580480390453441918284276743837849528408051325702330866238673315659438713071176215900052274651663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P03AtanShifted.hi) = q11EdgeS000G039082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (551440486469834147198903654972399390430718620435866611587650503380176823002945284395145141409008170413295303459891817090509405920605129323120249202532833241842584509149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (551440486469834147198903654972399390430718620435866611587650503380176823002945284395145141409008170413295303459891817090509405920605129323120249202532833241842584509149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P03AtanShifted.lo) = q11EdgeS000G039082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082P03AtanValue_exact : atanI q11EdgeS000G039082P03AtanArgument = q11EdgeS000G039082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082P03AtanArgument q11EdgeS000G039082P03AtanMagnitude q11EdgeS000G039082P03AtanPositive q11EdgeS000G039082P03AtanValue
    q11EdgeS000G039082P03AtanMagnitude_exact q11EdgeS000G039082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P03AtanArgument = N3.frac (2225860054077306968919) (86749187462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (86749187462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86749187462499999999 rfl
  have hInt7 : (0 : Int) * 86749187462500000000 ≤ (2225860054077306968919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225860054077306968919 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P03AtanPositive.lo = N3.frac (551440486469506742667238455816243073113760432812799240671846088705537863580480390453441918284276743837849528408051325702330866238673315659438713071176215900052274651663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d848bbe1e2beece
  have hBridge10 : q11EdgeS000G039082P03AtanPositive.hi = N3.frac (551440486469834147198903654972399390430718620435866611587650503380176823002945284395145141409008170413295303459891817090509405920605129323120249202532833241842584509149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9e945c17332ab6e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1684278868531 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (551440486469506742667238455816243073113760432812799240671846088705537863580480390453441918284276743837849528408051325702330866238673315659438713071176215900052274651663721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 143083238525733461297817234507273541952826158721137742058499965488489694609085778698308818155897064291403213148673981457745090897174779813500417383558225742201263275114496 rfl
  have hInt13 : (551440486469506742667238455816243073113760432812799240671846088705537863580480390453441918284276743837849528408051325702330866238673315659438713071176215900052274651663721 : Int) * 1099511627776 < ((1684278868531 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 216901819903665246062397926365771389227834585819901939197053891142101972527263257738988304180090125061286461378977247542768071507877484664251495519916974257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G039082P03AtanPositive.lo) = N3.frac (1684278868531) 1099511627776 := root129_rdn_cert (1684278868531 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1684278868533 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (551440486469834147198903654972399390430718620435866611587650503380176823002945284395145141409008170413295303459891817090509405920605129323120249202532833241842584509149847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 143083269648776813974256138308502413141786735928969884162129808559086427530048450040187612610919275009783009544918801848689666086526519999820593101096767210190240871350271 rfl
  have hInt17 : (551440486469834147198903654972399390430718620435866611587650503380176823002945284395145141409008170413295303459891817090509405920605129323120249202532833241842584509149847 : Int) * 1099511627776 ≤ (1684278868533 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 216901788780621893385959022564542518038874008612069797093424048071505239606300586397109509725067914342906664982732427151823496318525744477931319802378432789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G039082P03AtanPositive.hi) = N3.frac (1684278868533) 1099511627776 := root129_rup_cert (1684278868533 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082P03AtanValue.lo = N3.frac (1684278868531) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G039082P03AtanValue.hi = N3.frac (1684278868533) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684278868531 : Int) * 1099511627776 = (1684278868531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082P03AtanPositive.lo) = q11EdgeS000G039082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684278868533 : Int) * 1099511627776 = (1684278868533 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082P03AtanPositive.hi) = q11EdgeS000G039082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082P03 : EV := ⟨⟨((-710957328633 : Rat) / 1099511627776), ((-177739332157 : Rat) / 274877906944)⟩, ⟨((1268486157155 : Rat) / 2199023255552), ((158560769645 : Rat) / 274877906944)⟩, ⟨((1684278868531 : Rat) / 1099511627776), ((1684278868533 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G039082P03AtU_exact : edge q11EdgeS000G039082P03U q11EdgeS000G039082Y = q11EdgeS000G039082P03 := by
  refine q11Edge082_exact q11EdgeS000G039082P03U q11EdgeS000G039082Y q11EdgeS000G039082P03LogArgument q11EdgeS000G039082P03AtanArgument q11EdgeS000G039082P03LogValue q11EdgeS000G039082P03AtanValue q11EdgeS000G039082P03
    q11EdgeS000G039082P03LogArgument_exact q11EdgeS000G039082P03AtanArgument_exact q11EdgeS000G039082P03LogValue_exact q11EdgeS000G039082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P03U = N3.frac (2225860054077306968919) (1251148021056105561250) := rfl
  have hBridge5 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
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
  have hInt17 : 0 < (1251148021056105561250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251148021056105561249 rfl
  have hInt18 : (0 : Int) * 1251148021056105561250 ≤ (2225860054077306968919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225860054077306968919 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082P03LogValue.lo = N3.frac (1268486157155) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G039082P03LogValue.hi = N3.frac (158560769645) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1268486157155 : Int) * (2199023255552 : Int) = (1268486157155 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.lo) = N3.frac (1268486157155) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158560769645 : Int) * (274877906944 : Int) = (158560769645 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.hi) = N3.frac (158560769645) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082P03AtanValue.lo = N3.frac (1684278868531) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G039082P03AtanValue.hi = N3.frac (1684278868533) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1268486157155 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930537098397 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.lo) - (1 : Rat)) = N3.frac (-930537098397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251148021056105561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2225860054077306968919 : Int) * (-930537098397 : Int) * (2751303594440239496546547138560000 : Int) = (-2071245356158886735981753323722843 : Int) * 1251148021056105561250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2071245356158886735981753323722843) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (1684278868531 : Int) * (8597823732625748426707959808 : Int) = (913186395658269443703671875 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082P03AtanValue.lo) = N3.frac (913186395658269443703671875) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2071245356158886735981753323722843 : Int) * 8597823732625748426707959808 + (913186395658269443703671875 : Int) * 2751303594440239496546547138560000) * (2751303594440239496546547138560000 : Int) = (-1779025709548240513996578323722843 : Int) * 2751303594440239496546547138560000 * 8597823732625748426707959808 := rfl
  have hBridge57 : ((q11EdgeS000G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P03AtanValue.lo)) = N3.frac (-1779025709548240513996578323722843) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158560769645 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-116317137299 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.hi) - (1 : Rat)) = N3.frac (-116317137299) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251148021056105561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343912949305029937068318392320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2225860054077306968919 : Int) * (-116317137299 : Int) * (343912949305029937068318392320000 : Int) = (-258905669518469679463920848609781 : Int) * 1251148021056105561250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.hi) - (1 : Rat))) = N3.frac (-258905669518469679463920848609781) (343912949305029937068318392320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (1684278868533 : Int) * (8597823732625748426707959808 : Int) = (913186395659353808546953125 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082P03AtanValue.hi) = N3.frac (913186395659353808546953125) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343912949305029937068318392320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343912949305029937068318392320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-258905669518469679463920848609781 : Int) * 8597823732625748426707959808 + (913186395659353808546953125 : Int) * 343912949305029937068318392320000) * (343912949305029937068318392320000 : Int) = (-222378213692095527122042723609781 : Int) * 343912949305029937068318392320000 * 8597823732625748426707959808 := rfl
  have hBridge77 : ((q11EdgeS000G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P03AtanValue.hi)) = N3.frac (-222378213692095527122042723609781) (343912949305029937068318392320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751303594440239496546547138560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-710957328633 : Int) * 2751303594440239496546547138560000 ≤ (-1779025709548240513996578323722843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 864190284341238559847123183992832 rfl
  have hInt80 : (-1779025709548240513996578323722843 : Int) * 1099511627776 < ((-710957328633 : Int)+1) * 2751303594440239496546547138560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887113310099000936699423954567167 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P03AtanValue.lo))) = N3.frac (-710957328633) 1099511627776 := root129_rdn_cert (-710957328633 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343912949305029937068318392320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-710957328628 : Int)-1) * 343912949305029937068318392320000 < (-222378213692095527122042723609781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309662240517676426648415784402943 rfl
  have hInt84 : (-222378213692095527122042723609781 : Int) * 1099511627776 ≤ (-710957328628 : Int) * 343912949305029937068318392320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34250708787353510419902607917056 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P03AtanValue.hi))) = N3.frac (-710957328628) 1099511627776 := root129_rup_cert (-710957328628 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082P03.g.lo = N3.frac (-710957328633) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-710957328633 : Int) * 1099511627776 = (-710957328633 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P03AtanValue.lo))) = q11EdgeS000G039082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082P03.g.hi = N3.frac (-177739332157) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-710957328628 : Int) * 274877906944 = (-177739332157 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P03AtanValue.hi))) = q11EdgeS000G039082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082P03.l.lo = N3.frac (1268486157155) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1268486157155 : Int) * 2199023255552 = (1268486157155 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.lo) = q11EdgeS000G039082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082P03.l.hi = N3.frac (158560769645) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158560769645 : Int) * 274877906944 = (158560769645 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P03LogValue.hi) = q11EdgeS000G039082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082P03.a.lo = N3.frac (1684278868531) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1684278868531 : Int) * 1099511627776 = (1684278868531 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G039082P03AtanValue.lo = q11EdgeS000G039082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082P03.a.hi = N3.frac (1684278868533) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1684278868533 : Int) * 1099511627776 = (1684278868533 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G039082P03AtanValue.hi = q11EdgeS000G039082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082P03_exact : edge (q11EdgeS000G039082X - pinnedEdge 3) q11EdgeS000G039082Y = q11EdgeS000G039082P03 := by
  rw [q11EdgeS000G039082P03U_exact]
  exact q11EdgeS000G039082P03AtU_exact

end Li2Lean.P0.Q11Data
end
