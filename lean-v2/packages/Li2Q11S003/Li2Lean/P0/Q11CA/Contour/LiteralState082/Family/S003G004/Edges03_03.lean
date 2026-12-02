/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G004.Coordinates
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
def q11EdgeS003G004082P03U : Rat := ((554465070387386720079 : Rat) / 315366911264981011250)
def q11EdgeS003G004082P03LogArgument : Rat := ((312129754706154372723953814453565501766241 : Rat) / 99456288720814407053352433823072626562500)
def q11EdgeS003G004082P03AtanArgument : Rat := ((184821690129128906693 : Rat) / 22847903931250000000)
theorem q11EdgeS003G004082P03U_exact : q11EdgeS003G004082X - pinnedEdge 3 = q11EdgeS003G004082P03U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315366911264981011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 32 - (20 : Int) * 1261467645059924045000) * (315366911264981011250 : Int) = (554465070387386720079 : Int) * 1261467645059924045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G004082X - pinnedEdge 3) = N3.frac (554465070387386720079) (315366911264981011250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082P03U = N3.frac (554465070387386720079) (315366911264981011250) := rfl
  have hInt9 : (315366911264981011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315366911264981011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (554465070387386720079 : Int) * 315366911264981011250 = (554465070387386720079 : Int) * 315366911264981011250 := rfl
  have hBridge12 : (q11EdgeS003G004082X - pinnedEdge 3) = q11EdgeS003G004082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082P03LogArgument_exact : q11EdgeS003G004082P03U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082P03LogArgument := by
  have hBridge1 : q11EdgeS003G004082P03U = N3.frac (554465070387386720079) (315366911264981011250) := rfl
  have hInt2 : (315366911264981011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315366911264981011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99456288720814407053352433823072626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554465070387386720079 : Int) * (554465070387386720079 : Int) * (99456288720814407053352433823072626562500 : Int) = (307431514279689709881414751953565501766241 : Int) * 315366911264981011250 * 315366911264981011250 := rfl
  have hBridge6 : (q11EdgeS003G004082P03U * q11EdgeS003G004082P03U) = N3.frac (307431514279689709881414751953565501766241) (99456288720814407053352433823072626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03U ^ 2) = (q11EdgeS003G004082P03U * q11EdgeS003G004082P03U) := pow_two q11EdgeS003G004082P03U
  have hBridge8 : (q11EdgeS003G004082P03U ^ 2) = N3.frac (307431514279689709881414751953565501766241) (99456288720814407053352433823072626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt10 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54834969435000000 : Int) * (54834969435000000 : Int) * (63652024781321220514145557646766481 : Int) = (3006873872937384219225000000000000 : Int) * 252293529011984809 * 252293529011984809 := rfl
  have hBridge14 : (q11EdgeS003G004082Y * q11EdgeS003G004082Y) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G004082Y ^ 2) = (q11EdgeS003G004082Y * q11EdgeS003G004082Y) := pow_two q11EdgeS003G004082Y
  have hBridge16 : (q11EdgeS003G004082Y ^ 2) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := hBridge15.trans hBridge14
  have hInt17 : (99456288720814407053352433823072626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99456288720814407053352433823072626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((307431514279689709881414751953565501766241 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 99456288720814407053352433823072626562500) * (99456288720814407053352433823072626562500 : Int) = (312129754706154372723953814453565501766241 : Int) * 99456288720814407053352433823072626562500 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082P03U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (312129754706154372723953814453565501766241) (99456288720814407053352433823072626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082P03LogArgument = N3.frac (312129754706154372723953814453565501766241) (99456288720814407053352433823072626562500) := rfl
  have hInt23 : (99456288720814407053352433823072626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99456288720814407053352433823072626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (312129754706154372723953814453565501766241 : Int) * 99456288720814407053352433823072626562500 = (312129754706154372723953814453565501766241 : Int) * 99456288720814407053352433823072626562500 := rfl
  have hBridge26 : ((q11EdgeS003G004082P03U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082P03AtanArgument_exact : q11EdgeS003G004082P03U / q11EdgeS003G004082Y = q11EdgeS003G004082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G004082P03U = N3.frac (554465070387386720079) (315366911264981011250) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (315366911264981011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22847903931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (554465070387386720079 : Int) * 252293529011984809 * (22847903931250000000 : Int) = (184821690129128906693 : Int) * 315366911264981011250 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082P03U / q11EdgeS003G004082Y) = N3.frac (184821690129128906693) (22847903931250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082P03AtanArgument = N3.frac (184821690129128906693) (22847903931250000000) := rfl
  have hInt10 : (22847903931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22847903931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (184821690129128906693 : Int) * 22847903931250000000 = (184821690129128906693 : Int) * 22847903931250000000 := rfl
  have hBridge13 : (q11EdgeS003G004082P03U / q11EdgeS003G004082Y) = q11EdgeS003G004082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082P03LogK : Int := 2
def q11EdgeS003G004082P03LogDown : Rat := ((215666537461 : Rat) / 274877906944)
def q11EdgeS003G004082P03LogUp : Rat := ((862666149845 : Rat) / 1099511627776)
def q11EdgeS003G004082P03LogY : Rat := ((-59211369483 : Rat) / 490544444405)
theorem q11EdgeS003G004082P03LogK_exact : logRed q11EdgeS003G004082P03LogArgument = q11EdgeS003G004082P03LogK := by
  have hBridge1 : q11EdgeS003G004082P03LogArgument = N3.frac (312129754706154372723953814453565501766241) (99456288720814407053352433823072626562500) := rfl
  have hInt2 : (99456288720814407053352433823072626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (780324231911604227106531007059147894861 : Int) * 312129754706154372723953814453565501766241 + (-2448939270009822182757935531985938078459 : Int) * 99456288720814407053352433823072626562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082P03LogArgument.num = (312129754706154372723953814453565501766241 : Int) ∧ q11EdgeS003G004082P03LogArgument.den = (99456288720814407053352433823072626562500 : Nat) := N3.canonical hInt2 (780324231911604227106531007059147894861) (-2448939270009822182757935531985938078459) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 312129754706154372723953814453565501766241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (312129754706154372723953814453565501766241 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 312129754706154372723953814453565501766241 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99456288720814407053352433823072626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99456288720814407053352433823072626562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99456288720814407053352433823072626562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (99456288720814407053352433823072626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (198912577441628814106704867646145253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (312129754706154372723953814453565501766241 : Int) * 1 * (198912577441628814106704867646145253125000 : Int) = (312129754706154372723953814453565501766241 : Int) * 99456288720814407053352433823072626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082P03LogArgument / pow2z (1 : Int)) = N3.frac (312129754706154372723953814453565501766241) (198912577441628814106704867646145253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (198912577441628814106704867646145253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198912577441628814106704867646145253124999 rfl
  have hInt41 : (4 : Int) * 198912577441628814106704867646145253125000 < (312129754706154372723953814453565501766241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140738954351947861745041972776115492798722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G004082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G004082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 312129754706154372723953814453565501766241 : Int) - (Nat.log2 99456288720814407053352433823072626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G004082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G004082P03LogDown_exact : rdn (q11EdgeS003G004082P03LogArgument / pow2z q11EdgeS003G004082P03LogK) = q11EdgeS003G004082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G004082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P03LogArgument = N3.frac (312129754706154372723953814453565501766241) (99456288720814407053352433823072626562500) := rfl
  have hInt10 : (99456288720814407053352433823072626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (312129754706154372723953814453565501766241 : Int) * 1 * (397825154883257628213409735292290506250000 : Int) = (312129754706154372723953814453565501766241 : Int) * 99456288720814407053352433823072626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P03LogArgument / pow2z q11EdgeS003G004082P03LogK) = N3.frac (312129754706154372723953814453565501766241) (397825154883257628213409735292290506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (397825154883257628213409735292290506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (862666149844 : Int) * 397825154883257628213409735292290506250000 ≤ (312129754706154372723953814453565501766241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54557491649308920656623811396726429710016 rfl
  have hInt18 : (312129754706154372723953814453565501766241 : Int) * 1099511627776 < ((862666149844 : Int)+1) * 397825154883257628213409735292290506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343267663233948707556785923895564076539983 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082P03LogArgument / pow2z q11EdgeS003G004082P03LogK)) = N3.frac (862666149844) 1099511627776 := root129_rdn_cert (862666149844 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P03LogDown = N3.frac (215666537461) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (862666149844 : Int) * 274877906944 = (215666537461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082P03LogArgument / pow2z q11EdgeS003G004082P03LogK)) = q11EdgeS003G004082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P03LogUp_exact : rup (q11EdgeS003G004082P03LogArgument / pow2z q11EdgeS003G004082P03LogK) = q11EdgeS003G004082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G004082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P03LogArgument = N3.frac (312129754706154372723953814453565501766241) (99456288720814407053352433823072626562500) := rfl
  have hInt10 : (99456288720814407053352433823072626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (312129754706154372723953814453565501766241 : Int) * 1 * (397825154883257628213409735292290506250000 : Int) = (312129754706154372723953814453565501766241 : Int) * 99456288720814407053352433823072626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P03LogArgument / pow2z q11EdgeS003G004082P03LogK) = N3.frac (312129754706154372723953814453565501766241) (397825154883257628213409735292290506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (397825154883257628213409735292290506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((862666149845 : Int)-1) * 397825154883257628213409735292290506250000 < (312129754706154372723953814453565501766241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54557491649308920656623811396726429710015 rfl
  have hInt18 : (312129754706154372723953814453565501766241 : Int) * 1099511627776 ≤ (862666149845 : Int) * 397825154883257628213409735292290506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343267663233948707556785923895564076539984 rfl
  have hBridge19 : (rup (q11EdgeS003G004082P03LogArgument / pow2z q11EdgeS003G004082P03LogK)) = N3.frac (862666149845) 1099511627776 := root129_rup_cert (862666149845 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P03LogUp = N3.frac (862666149845) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (862666149845 : Int) * 1099511627776 = (862666149845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082P03LogArgument / pow2z q11EdgeS003G004082P03LogK)) = q11EdgeS003G004082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P03LogY_exact : logCoordinate q11EdgeS003G004082P03LogDown = q11EdgeS003G004082P03LogY := by
  have hBridge1 : q11EdgeS003G004082P03LogDown = N3.frac (215666537461) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((215666537461 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-59211369483 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082P03LogDown - (1 : Rat)) = N3.frac (-59211369483) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((215666537461 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (490544444405 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082P03LogDown + (1 : Rat)) = N3.frac (490544444405) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-59211369483 : Int) * 274877906944 * (490544444405 : Int) = (-59211369483 : Int) * 274877906944 * (490544444405 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082P03LogDown - (1 : Rat)) / (q11EdgeS003G004082P03LogDown + (1 : Rat))) = N3.frac (-59211369483) (490544444405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082P03LogDown = ((q11EdgeS003G004082P03LogDown - (1 : Rat)) / (q11EdgeS003G004082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082P03LogDown = N3.frac (-59211369483) (490544444405) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt23 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-59211369483 : Int) * 490544444405 = (-59211369483 : Int) * 490544444405 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082P03LogDown = q11EdgeS003G004082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082P03LogH0 : Rat := ((8918646104881369461247333223850706439684722601056726719580515376997599206838556992502781382775888977717965307557149924 : Rat) / 8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875)
def q11EdgeS003G004082P03LogH1 : Rat := ((37208249955789894242923084391447579064073075970817080782621113892009935049146828897592666288523 : Rat) / 110647302890522241628196518597098668104190118200755000411315673759814468238313267578275762890625)
def q11EdgeS003G004082P03LogH2 : Rat := ((30977080655319206166358305877484617935797961571687012183176032138208544 : Rat) / 153272010567144306630199986446316803451594224915813414014016448157671875)
def q11EdgeS003G004082P03LogH3 : Rat := ((644255172548967271240378420027534274120436109447 : Rat) / 4458658103734481539627317705536579798956877448125)
def q11EdgeS003G004082P03LogH4 : Rat := ((2678526247787182587029876 : Rat) / 23822751341724403444598475)
def q11EdgeS003G004082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P03LogP1 : Rat := ((3505986276052343687289 : Rat) / 240633851936610135804025)
def q11EdgeS003G004082P03LogP2 : Rat := ((12291939767867380674543679153127008620169521 : Rat) / 57904650697850409605549580591384153233206200625)
def q11EdgeS003G004082P03LogP3 : Rat := ((43095372132205067884402235097862430931610865905207956785392918569 : Rat) / 13933819142467664239109089676937891222872202265073946728546949832515625)
def q11EdgeS003G004082P03LogP4 : Rat := ((151091783256879596302853817956193367176880761833161013525565366976988791656570777369441 : Rat) / 3352948572440067928127167230215111154672427824265303042767141629085286916312523259947750390625)
def q11EdgeS003G004082P03LogP5 : Rat := ((529725718522895148276961296935417455309751534187809718466717618244594804329732479249241040844437657728735449 : Rat) / 806832930331611630023835245856147768113679920763964368261455526576159771854738745094805160861327147264073992197265625)
def q11EdgeS003G004082P03LogP6 : Rat := ((1857211099213237179005314612667079005936775573141811446381550436832213590724609402551643532755402833467077936279906466331865007761 : Rat) / 194151315894998314018072907373965053135248690337199263152663686610052197927097068284903242951217997454873293831069761074538870238515869140625)
theorem q11EdgeS003G004082P03LogH6_exact : hsum (q11EdgeS003G004082P03LogY ^ 2) 6 0 = q11EdgeS003G004082P03LogH6 := by
  have hBridge1 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt2 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge6 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge8 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082P03LogH5_exact : hsum (q11EdgeS003G004082P03LogY ^ 2) 5 1 = q11EdgeS003G004082P03LogH5 := by
  have hBridge1 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt2 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge6 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge8 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3505986276052343687289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 240633851936610135804025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH6)) = q11EdgeS003G004082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P03LogY ^ 2) 5 0 q11EdgeS003G004082P03LogH6 q11EdgeS003G004082P03LogH5 q11EdgeS003G004082P03LogH6_exact hBridge32
theorem q11EdgeS003G004082P03LogH4_exact : hsum (q11EdgeS003G004082P03LogY ^ 2) 4 2 = q11EdgeS003G004082P03LogH4 := by
  have hBridge1 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt2 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge6 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge8 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P03LogH4 = N3.frac (2678526247787182587029876) (23822751341724403444598475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2646972371302711493844275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3505986276052343687289 : Int) * (1 : Int) * (2646972371302711493844275 : Int) = (3505986276052343687289 : Int) * 240633851936610135804025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH5) = N3.frac (3505986276052343687289) (2646972371302711493844275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2646972371302711493844275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23822751341724403444598475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2646972371302711493844275 + (3505986276052343687289 : Int) * 9) * (23822751341724403444598475 : Int) = (2678526247787182587029876 : Int) * 9 * 2646972371302711493844275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH5)) = N3.frac (2678526247787182587029876) (23822751341724403444598475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23822751341724403444598475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23822751341724403444598475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2678526247787182587029876 : Int) * 23822751341724403444598475 = (2678526247787182587029876 : Int) * 23822751341724403444598475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH5)) = q11EdgeS003G004082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P03LogY ^ 2) 4 1 q11EdgeS003G004082P03LogH5 q11EdgeS003G004082P03LogH4 q11EdgeS003G004082P03LogH5_exact hBridge32
theorem q11EdgeS003G004082P03LogH3_exact : hsum (q11EdgeS003G004082P03LogY ^ 2) 3 3 = q11EdgeS003G004082P03LogH3 := by
  have hBridge1 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt2 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge6 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge8 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P03LogH3 = N3.frac (644255172548967271240378420027534274120436109447) (4458658103734481539627317705536579798956877448125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P03LogH4 = N3.frac (2678526247787182587029876) (23822751341724403444598475) := rfl
  have hInt19 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23822751341724403444598475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (636951157676354505661045386505225685565268206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3505986276052343687289 : Int) * (2678526247787182587029876 : Int) * (636951157676354505661045386505225685565268206875 : Int) = (1043430696087537939904719074615512650738271796 : Int) * 240633851936610135804025 * 23822751341724403444598475 := rfl
  have hBridge23 : ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH4) = N3.frac (1043430696087537939904719074615512650738271796) (636951157676354505661045386505225685565268206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (636951157676354505661045386505225685565268206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4458658103734481539627317705536579798956877448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 636951157676354505661045386505225685565268206875 + (1043430696087537939904719074615512650738271796 : Int) * 7) * (4458658103734481539627317705536579798956877448125 : Int) = (644255172548967271240378420027534274120436109447 : Int) * 7 * 636951157676354505661045386505225685565268206875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH4)) = N3.frac (644255172548967271240378420027534274120436109447) (4458658103734481539627317705536579798956877448125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4458658103734481539627317705536579798956877448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4458658103734481539627317705536579798956877448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (644255172548967271240378420027534274120436109447 : Int) * 4458658103734481539627317705536579798956877448125 = (644255172548967271240378420027534274120436109447 : Int) * 4458658103734481539627317705536579798956877448125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH4)) = q11EdgeS003G004082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P03LogY ^ 2) 3 2 q11EdgeS003G004082P03LogH4 q11EdgeS003G004082P03LogH3 q11EdgeS003G004082P03LogH4_exact hBridge32
theorem q11EdgeS003G004082P03LogH2_exact : hsum (q11EdgeS003G004082P03LogY ^ 2) 2 4 = q11EdgeS003G004082P03LogH2 := by
  have hBridge1 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt2 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge6 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge8 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P03LogH2 = N3.frac (30977080655319206166358305877484617935797961571687012183176032138208544) (153272010567144306630199986446316803451594224915813414014016448157671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P03LogH3 = N3.frac (644255172548967271240378420027534274120436109447) (4458658103734481539627317705536579798956877448125) := rfl
  have hInt19 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4458658103734481539627317705536579798956877448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153272010567144306630199986446316803451594224915813414014016448157671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3505986276052343687289 : Int) * (644255172548967271240378420027534274120436109447 : Int) * (153272010567144306630199986446316803451594224915813414014016448157671875 : Int) = (322678541890344840318308588221257245479116588524329380372742506674169 : Int) * 240633851936610135804025 * 4458658103734481539627317705536579798956877448125 := rfl
  have hBridge23 : ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH3) = N3.frac (322678541890344840318308588221257245479116588524329380372742506674169) (153272010567144306630199986446316803451594224915813414014016448157671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153272010567144306630199986446316803451594224915813414014016448157671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153272010567144306630199986446316803451594224915813414014016448157671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153272010567144306630199986446316803451594224915813414014016448157671875 + (322678541890344840318308588221257245479116588524329380372742506674169 : Int) * 5) * (153272010567144306630199986446316803451594224915813414014016448157671875 : Int) = (30977080655319206166358305877484617935797961571687012183176032138208544 : Int) * 5 * 153272010567144306630199986446316803451594224915813414014016448157671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH3)) = N3.frac (30977080655319206166358305877484617935797961571687012183176032138208544) (153272010567144306630199986446316803451594224915813414014016448157671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153272010567144306630199986446316803451594224915813414014016448157671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153272010567144306630199986446316803451594224915813414014016448157671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30977080655319206166358305877484617935797961571687012183176032138208544 : Int) * 153272010567144306630199986446316803451594224915813414014016448157671875 = (30977080655319206166358305877484617935797961571687012183176032138208544 : Int) * 153272010567144306630199986446316803451594224915813414014016448157671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH3)) = q11EdgeS003G004082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P03LogY ^ 2) 2 3 q11EdgeS003G004082P03LogH3 q11EdgeS003G004082P03LogH2 q11EdgeS003G004082P03LogH3_exact hBridge32
theorem q11EdgeS003G004082P03LogH1_exact : hsum (q11EdgeS003G004082P03LogY ^ 2) 1 5 = q11EdgeS003G004082P03LogH1 := by
  have hBridge1 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt2 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge6 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge8 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P03LogH1 = N3.frac (37208249955789894242923084391447579064073075970817080782621113892009935049146828897592666288523) (110647302890522241628196518597098668104190118200755000411315673759814468238313267578275762890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P03LogH2 = N3.frac (30977080655319206166358305877484617935797961571687012183176032138208544) (153272010567144306630199986446316803451594224915813414014016448157671875) := rfl
  have hInt19 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153272010567144306630199986446316803451594224915813414014016448157671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36882434296840747209398839532366222701396706066918333470438557919938156079437755859425254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3505986276052343687289 : Int) * (30977080655319206166358305877484617935797961571687012183176032138208544 : Int) * (36882434296840747209398839532366222701396706066918333470438557919938156079437755859425254296875 : Int) = (108605219649715677841414953027118787558789967966249104060851990690592989903024346055803997216 : Int) * 240633851936610135804025 * 153272010567144306630199986446316803451594224915813414014016448157671875 := rfl
  have hBridge23 : ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH2) = N3.frac (108605219649715677841414953027118787558789967966249104060851990690592989903024346055803997216) (36882434296840747209398839532366222701396706066918333470438557919938156079437755859425254296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36882434296840747209398839532366222701396706066918333470438557919938156079437755859425254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110647302890522241628196518597098668104190118200755000411315673759814468238313267578275762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36882434296840747209398839532366222701396706066918333470438557919938156079437755859425254296875 + (108605219649715677841414953027118787558789967966249104060851990690592989903024346055803997216 : Int) * 3) * (110647302890522241628196518597098668104190118200755000411315673759814468238313267578275762890625 : Int) = (37208249955789894242923084391447579064073075970817080782621113892009935049146828897592666288523 : Int) * 3 * 36882434296840747209398839532366222701396706066918333470438557919938156079437755859425254296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH2)) = N3.frac (37208249955789894242923084391447579064073075970817080782621113892009935049146828897592666288523) (110647302890522241628196518597098668104190118200755000411315673759814468238313267578275762890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110647302890522241628196518597098668104190118200755000411315673759814468238313267578275762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110647302890522241628196518597098668104190118200755000411315673759814468238313267578275762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37208249955789894242923084391447579064073075970817080782621113892009935049146828897592666288523 : Int) * 110647302890522241628196518597098668104190118200755000411315673759814468238313267578275762890625 = (37208249955789894242923084391447579064073075970817080782621113892009935049146828897592666288523 : Int) * 110647302890522241628196518597098668104190118200755000411315673759814468238313267578275762890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH2)) = q11EdgeS003G004082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P03LogY ^ 2) 1 4 q11EdgeS003G004082P03LogH2 q11EdgeS003G004082P03LogH1 q11EdgeS003G004082P03LogH2_exact hBridge32
theorem q11EdgeS003G004082P03LogH0_exact : hsum (q11EdgeS003G004082P03LogY ^ 2) 0 6 = q11EdgeS003G004082P03LogH0 := by
  have hBridge1 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt2 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge6 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge8 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P03LogH0 = N3.frac (8918646104881369461247333223850706439684722601056726719580515376997599206838556992502781382775888977717965307557149924) (8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P03LogH1 = N3.frac (37208249955789894242923084391447579064073075970817080782621113892009935049146828897592666288523) (110647302890522241628196518597098668104190118200755000411315673759814468238313267578275762890625) := rfl
  have hInt19 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110647302890522241628196518597098668104190118200755000411315673759814468238313267578275762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3505986276052343687289 : Int) * (37208249955789894242923084391447579064073075970817080782621113892009935049146828897592666288523 : Int) * (8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875 : Int) = (43483871233641530985145519433080990434243472653118668704504584659841716436430796459924613301290357813151393387228049 : Int) * 240633851936610135804025 * 110647302890522241628196518597098668104190118200755000411315673759814468238313267578275762890625 := rfl
  have hBridge23 : ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH1) = N3.frac (43483871233641530985145519433080990434243472653118668704504584659841716436430796459924613301290357813151393387228049) (8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875 + (43483871233641530985145519433080990434243472653118668704504584659841716436430796459924613301290357813151393387228049 : Int) * 1) * (8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875 : Int) = (8918646104881369461247333223850706439684722601056726719580515376997599206838556992502781382775888977717965307557149924 : Int) * 1 * 8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH1)) = N3.frac (8918646104881369461247333223850706439684722601056726719580515376997599206838556992502781382775888977717965307557149924) (8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8918646104881369461247333223850706439684722601056726719580515376997599206838556992502781382775888977717965307557149924 : Int) * 8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875 = (8918646104881369461247333223850706439684722601056726719580515376997599206838556992502781382775888977717965307557149924 : Int) * 8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P03LogY ^ 2) * q11EdgeS003G004082P03LogH1)) = q11EdgeS003G004082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P03LogY ^ 2) 0 5 q11EdgeS003G004082P03LogH1 q11EdgeS003G004082P03LogH0 q11EdgeS003G004082P03LogH1_exact hBridge32
theorem q11EdgeS003G004082P03LogP0_exact : (q11EdgeS003G004082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P03LogP0 := by
  have hBridge1 : q11EdgeS003G004082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082P03LogP1_exact : (q11EdgeS003G004082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P03LogP1 := by
  have hBridge1 : q11EdgeS003G004082P03LogP1 = N3.frac (3505986276052343687289) (240633851936610135804025) := rfl
  have hBridge2 : q11EdgeS003G004082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt4 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge8 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge10 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3505986276052343687289 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 1 * 240633851936610135804025 := rfl
  have hBridge15 : (q11EdgeS003G004082P03LogP0 * (q11EdgeS003G004082P03LogY ^ 2)) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3505986276052343687289 : Int) * 240633851936610135804025 = (3505986276052343687289 : Int) * 240633851936610135804025 := rfl
  have hBridge19 : (q11EdgeS003G004082P03LogP0 * (q11EdgeS003G004082P03LogY ^ 2)) = q11EdgeS003G004082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P03LogY ^ 2) 0 q11EdgeS003G004082P03LogP0 q11EdgeS003G004082P03LogP1 q11EdgeS003G004082P03LogP0_exact hBridge19
theorem q11EdgeS003G004082P03LogP2_exact : (q11EdgeS003G004082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P03LogP2 := by
  have hBridge1 : q11EdgeS003G004082P03LogP2 = N3.frac (12291939767867380674543679153127008620169521) (57904650697850409605549580591384153233206200625) := rfl
  have hBridge2 : q11EdgeS003G004082P03LogP1 = N3.frac (3505986276052343687289) (240633851936610135804025) := rfl
  have hBridge3 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt4 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge8 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge10 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge9.trans hBridge8
  have hInt11 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57904650697850409605549580591384153233206200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3505986276052343687289 : Int) * (3505986276052343687289 : Int) * (57904650697850409605549580591384153233206200625 : Int) = (12291939767867380674543679153127008620169521 : Int) * 240633851936610135804025 * 240633851936610135804025 := rfl
  have hBridge15 : (q11EdgeS003G004082P03LogP1 * (q11EdgeS003G004082P03LogY ^ 2)) = N3.frac (12291939767867380674543679153127008620169521) (57904650697850409605549580591384153233206200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57904650697850409605549580591384153233206200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57904650697850409605549580591384153233206200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12291939767867380674543679153127008620169521 : Int) * 57904650697850409605549580591384153233206200625 = (12291939767867380674543679153127008620169521 : Int) * 57904650697850409605549580591384153233206200625 := rfl
  have hBridge19 : (q11EdgeS003G004082P03LogP1 * (q11EdgeS003G004082P03LogY ^ 2)) = q11EdgeS003G004082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P03LogY ^ 2) 1 q11EdgeS003G004082P03LogP1 q11EdgeS003G004082P03LogP2 q11EdgeS003G004082P03LogP1_exact hBridge19
theorem q11EdgeS003G004082P03LogP3_exact : (q11EdgeS003G004082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P03LogP3 := by
  have hBridge1 : q11EdgeS003G004082P03LogP3 = N3.frac (43095372132205067884402235097862430931610865905207956785392918569) (13933819142467664239109089676937891222872202265073946728546949832515625) := rfl
  have hBridge2 : q11EdgeS003G004082P03LogP2 = N3.frac (12291939767867380674543679153127008620169521) (57904650697850409605549580591384153233206200625) := rfl
  have hBridge3 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt4 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge8 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge10 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge9.trans hBridge8
  have hInt11 : (57904650697850409605549580591384153233206200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13933819142467664239109089676937891222872202265073946728546949832515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12291939767867380674543679153127008620169521 : Int) * (3505986276052343687289 : Int) * (13933819142467664239109089676937891222872202265073946728546949832515625 : Int) = (43095372132205067884402235097862430931610865905207956785392918569 : Int) * 57904650697850409605549580591384153233206200625 * 240633851936610135804025 := rfl
  have hBridge15 : (q11EdgeS003G004082P03LogP2 * (q11EdgeS003G004082P03LogY ^ 2)) = N3.frac (43095372132205067884402235097862430931610865905207956785392918569) (13933819142467664239109089676937891222872202265073946728546949832515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13933819142467664239109089676937891222872202265073946728546949832515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13933819142467664239109089676937891222872202265073946728546949832515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43095372132205067884402235097862430931610865905207956785392918569 : Int) * 13933819142467664239109089676937891222872202265073946728546949832515625 = (43095372132205067884402235097862430931610865905207956785392918569 : Int) * 13933819142467664239109089676937891222872202265073946728546949832515625 := rfl
  have hBridge19 : (q11EdgeS003G004082P03LogP2 * (q11EdgeS003G004082P03LogY ^ 2)) = q11EdgeS003G004082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P03LogY ^ 2) 2 q11EdgeS003G004082P03LogP2 q11EdgeS003G004082P03LogP3 q11EdgeS003G004082P03LogP2_exact hBridge19
theorem q11EdgeS003G004082P03LogP4_exact : (q11EdgeS003G004082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P03LogP4 := by
  have hBridge1 : q11EdgeS003G004082P03LogP4 = N3.frac (151091783256879596302853817956193367176880761833161013525565366976988791656570777369441) (3352948572440067928127167230215111154672427824265303042767141629085286916312523259947750390625) := rfl
  have hBridge2 : q11EdgeS003G004082P03LogP3 = N3.frac (43095372132205067884402235097862430931610865905207956785392918569) (13933819142467664239109089676937891222872202265073946728546949832515625) := rfl
  have hBridge3 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt4 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge8 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge10 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge9.trans hBridge8
  have hInt11 : (13933819142467664239109089676937891222872202265073946728546949832515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3352948572440067928127167230215111154672427824265303042767141629085286916312523259947750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43095372132205067884402235097862430931610865905207956785392918569 : Int) * (3505986276052343687289 : Int) * (3352948572440067928127167230215111154672427824265303042767141629085286916312523259947750390625 : Int) = (151091783256879596302853817956193367176880761833161013525565366976988791656570777369441 : Int) * 13933819142467664239109089676937891222872202265073946728546949832515625 * 240633851936610135804025 := rfl
  have hBridge15 : (q11EdgeS003G004082P03LogP3 * (q11EdgeS003G004082P03LogY ^ 2)) = N3.frac (151091783256879596302853817956193367176880761833161013525565366976988791656570777369441) (3352948572440067928127167230215111154672427824265303042767141629085286916312523259947750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3352948572440067928127167230215111154672427824265303042767141629085286916312523259947750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3352948572440067928127167230215111154672427824265303042767141629085286916312523259947750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151091783256879596302853817956193367176880761833161013525565366976988791656570777369441 : Int) * 3352948572440067928127167230215111154672427824265303042767141629085286916312523259947750390625 = (151091783256879596302853817956193367176880761833161013525565366976988791656570777369441 : Int) * 3352948572440067928127167230215111154672427824265303042767141629085286916312523259947750390625 := rfl
  have hBridge19 : (q11EdgeS003G004082P03LogP3 * (q11EdgeS003G004082P03LogY ^ 2)) = q11EdgeS003G004082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P03LogY ^ 2) 3 q11EdgeS003G004082P03LogP3 q11EdgeS003G004082P03LogP4 q11EdgeS003G004082P03LogP3_exact hBridge19
theorem q11EdgeS003G004082P03LogP5_exact : (q11EdgeS003G004082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P03LogP5 := by
  have hBridge1 : q11EdgeS003G004082P03LogP5 = N3.frac (529725718522895148276961296935417455309751534187809718466717618244594804329732479249241040844437657728735449) (806832930331611630023835245856147768113679920763964368261455526576159771854738745094805160861327147264073992197265625) := rfl
  have hBridge2 : q11EdgeS003G004082P03LogP4 = N3.frac (151091783256879596302853817956193367176880761833161013525565366976988791656570777369441) (3352948572440067928127167230215111154672427824265303042767141629085286916312523259947750390625) := rfl
  have hBridge3 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt4 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge8 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge10 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge9.trans hBridge8
  have hInt11 : (3352948572440067928127167230215111154672427824265303042767141629085286916312523259947750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (806832930331611630023835245856147768113679920763964368261455526576159771854738745094805160861327147264073992197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151091783256879596302853817956193367176880761833161013525565366976988791656570777369441 : Int) * (3505986276052343687289 : Int) * (806832930331611630023835245856147768113679920763964368261455526576159771854738745094805160861327147264073992197265625 : Int) = (529725718522895148276961296935417455309751534187809718466717618244594804329732479249241040844437657728735449 : Int) * 3352948572440067928127167230215111154672427824265303042767141629085286916312523259947750390625 * 240633851936610135804025 := rfl
  have hBridge15 : (q11EdgeS003G004082P03LogP4 * (q11EdgeS003G004082P03LogY ^ 2)) = N3.frac (529725718522895148276961296935417455309751534187809718466717618244594804329732479249241040844437657728735449) (806832930331611630023835245856147768113679920763964368261455526576159771854738745094805160861327147264073992197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806832930331611630023835245856147768113679920763964368261455526576159771854738745094805160861327147264073992197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (806832930331611630023835245856147768113679920763964368261455526576159771854738745094805160861327147264073992197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (529725718522895148276961296935417455309751534187809718466717618244594804329732479249241040844437657728735449 : Int) * 806832930331611630023835245856147768113679920763964368261455526576159771854738745094805160861327147264073992197265625 = (529725718522895148276961296935417455309751534187809718466717618244594804329732479249241040844437657728735449 : Int) * 806832930331611630023835245856147768113679920763964368261455526576159771854738745094805160861327147264073992197265625 := rfl
  have hBridge19 : (q11EdgeS003G004082P03LogP4 * (q11EdgeS003G004082P03LogY ^ 2)) = q11EdgeS003G004082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P03LogY ^ 2) 4 q11EdgeS003G004082P03LogP4 q11EdgeS003G004082P03LogP5 q11EdgeS003G004082P03LogP4_exact hBridge19
theorem q11EdgeS003G004082P03LogP6_exact : (q11EdgeS003G004082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P03LogP6 := by
  have hBridge1 : q11EdgeS003G004082P03LogP6 = N3.frac (1857211099213237179005314612667079005936775573141811446381550436832213590724609402551643532755402833467077936279906466331865007761) (194151315894998314018072907373965053135248690337199263152663686610052197927097068284903242951217997454873293831069761074538870238515869140625) := rfl
  have hBridge2 : q11EdgeS003G004082P03LogP5 = N3.frac (529725718522895148276961296935417455309751534187809718466717618244594804329732479249241040844437657728735449) (806832930331611630023835245856147768113679920763964368261455526576159771854738745094805160861327147264073992197265625) := rfl
  have hBridge3 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hInt4 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge8 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge10 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge9.trans hBridge8
  have hInt11 : (806832930331611630023835245856147768113679920763964368261455526576159771854738745094805160861327147264073992197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (194151315894998314018072907373965053135248690337199263152663686610052197927097068284903242951217997454873293831069761074538870238515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (529725718522895148276961296935417455309751534187809718466717618244594804329732479249241040844437657728735449 : Int) * (3505986276052343687289 : Int) * (194151315894998314018072907373965053135248690337199263152663686610052197927097068284903242951217997454873293831069761074538870238515869140625 : Int) = (1857211099213237179005314612667079005936775573141811446381550436832213590724609402551643532755402833467077936279906466331865007761 : Int) * 806832930331611630023835245856147768113679920763964368261455526576159771854738745094805160861327147264073992197265625 * 240633851936610135804025 := rfl
  have hBridge15 : (q11EdgeS003G004082P03LogP5 * (q11EdgeS003G004082P03LogY ^ 2)) = N3.frac (1857211099213237179005314612667079005936775573141811446381550436832213590724609402551643532755402833467077936279906466331865007761) (194151315894998314018072907373965053135248690337199263152663686610052197927097068284903242951217997454873293831069761074538870238515869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (194151315894998314018072907373965053135248690337199263152663686610052197927097068284903242951217997454873293831069761074538870238515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (194151315894998314018072907373965053135248690337199263152663686610052197927097068284903242951217997454873293831069761074538870238515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1857211099213237179005314612667079005936775573141811446381550436832213590724609402551643532755402833467077936279906466331865007761 : Int) * 194151315894998314018072907373965053135248690337199263152663686610052197927097068284903242951217997454873293831069761074538870238515869140625 = (1857211099213237179005314612667079005936775573141811446381550436832213590724609402551643532755402833467077936279906466331865007761 : Int) * 194151315894998314018072907373965053135248690337199263152663686610052197927097068284903242951217997454873293831069761074538870238515869140625 := rfl
  have hBridge19 : (q11EdgeS003G004082P03LogP5 * (q11EdgeS003G004082P03LogY ^ 2)) = q11EdgeS003G004082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P03LogY ^ 2) 5 q11EdgeS003G004082P03LogP5 q11EdgeS003G004082P03LogP6 q11EdgeS003G004082P03LogP5_exact hBridge19
def q11EdgeS003G004082P03LogPositive : QI := ⟨((314378066549 : Rat) / 274877906944), ((1257512266203 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082P03LogPositive_exact : logPos q11EdgeS003G004082P03LogArgument q11EdgeS003G004082P03LogK = q11EdgeS003G004082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082P03LogArgument q11EdgeS003G004082P03LogK q11EdgeS003G004082P03LogDown q11EdgeS003G004082P03LogUp q11EdgeS003G004082P03LogY q11EdgeS003G004082P03LogH0 q11EdgeS003G004082P03LogP6 q11EdgeS003G004082P03LogPositive
    q11EdgeS003G004082P03LogDown_exact q11EdgeS003G004082P03LogUp_exact q11EdgeS003G004082P03LogY_exact q11EdgeS003G004082P03LogH0_exact q11EdgeS003G004082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P03LogDown = N3.frac (215666537461) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G004082P03LogUp = N3.frac (862666149845) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G004082P03LogY = N3.frac (-59211369483) (490544444405) := rfl
  have hBridge7 : q11EdgeS003G004082P03LogH0 = N3.frac (8918646104881369461247333223850706439684722601056726719580515376997599206838556992502781382775888977717965307557149924) (8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875) := rfl
  have hBridge8 : q11EdgeS003G004082P03LogP6 = N3.frac (1857211099213237179005314612667079005936775573141811446381550436832213590724609402551643532755402833467077936279906466331865007761) (194151315894998314018072907373965053135248690337199263152663686610052197927097068284903242951217997454873293831069761074538870238515869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (215666537461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215666537460 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (490544444405 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490544444404 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-59211369483 : Int) * 1 < (0 : Int) * 490544444405 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59211369482 rfl
  have hBridge16 : q11EdgeS003G004082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G004082P03LogY) = N3.frac (59211369483) (490544444405) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-59211369483) (490544444405))
  have hInt18 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-59211369483 : Int) * (8918646104881369461247333223850706439684722601056726719580515376997599206838556992502781382775888977717965307557149924 : Int) * (4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375 : Int) = (-528085249804249537052948497565845727030739563961530652035640426754967885840065538413635449360716814443445597992742136288389369292 : Int) * 490544444405 * 8875162233647727930262187704417625449250479128403608050876010792337757490402126196042856769474598619904813914169921875 := rfl
  have hBridge22 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogH0) = N3.frac (-528085249804249537052948497565845727030739563961530652035640426754967885840065538413635449360716814443445597992742136288389369292) (4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-528085249804249537052948497565845727030739563961530652035640426754967885840065538413635449360716814443445597992742136288389369292 : Int) * (4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375 : Int) = (-1056170499608499074105896995131691454061479127923061304071280853509935771680131076827270898721433628886891195985484272576778738584 : Int) * 1 * 4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogH0)) = N3.frac (-1056170499608499074105896995131691454061479127923061304071280853509935771680131076827270898721433628886891195985484272576778738584) (4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (194151315894998314018072907373965053135248690337199263152663686610052197927097068284903242951217997454873293831069761074538870238515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95239849386211593268407297476544714552116872122965304646998796843947093320196924056322207562687965079537523982034429873105765892729156859363575439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59211369483 : Int) * (1857211099213237179005314612667079005936775573141811446381550436832213590724609402551643532755402833467077936279906466331865007761 : Int) * (95239849386211593268407297476544714552116872122965304646998796843947093320196924056322207562687965079537523982034429873105765892729156859363575439453125 : Int) = (109968012603443557210596293951289447090874768998948888707616626309672250997168989035341248206887570236924269601426672286656958671015233557563 : Int) * 490544444405 * 194151315894998314018072907373965053135248690337199263152663686610052197927097068284903242951217997454873293831069761074538870238515869140625 := rfl
  have hBridge32 : ((-q11EdgeS003G004082P03LogY) * q11EdgeS003G004082P03LogP6) = N3.frac (109968012603443557210596293951289447090874768998948888707616626309672250997168989035341248206887570236924269601426672286656958671015233557563) (95239849386211593268407297476544714552116872122965304646998796843947093320196924056322207562687965079537523982034429873105765892729156859363575439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (490544444405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-59211369483 : Int) * (-59211369483 : Int) * (240633851936610135804025 : Int) = (3505986276052343687289 : Int) * 490544444405 * 490544444405 := rfl
  have hBridge37 : (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) = N3.frac (3505986276052343687289) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G004082P03LogY ^ 2) = (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogY) := pow_two q11EdgeS003G004082P03LogY
  have hBridge39 : (q11EdgeS003G004082P03LogY ^ 2) = N3.frac (3505986276052343687289) (240633851936610135804025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 240633851936610135804025 - (3505986276052343687289 : Int) * 1) * (240633851936610135804025 : Int) = (237127865660557792116736 : Int) * 1 * 240633851936610135804025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G004082P03LogY ^ 2)) = N3.frac (237127865660557792116736) (240633851936610135804025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (95239849386211593268407297476544714552116872122965304646998796843947093320196924056322207562687965079537523982034429873105765892729156859363575439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (240633851936610135804025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (93852224153127964413041874176172590731460433454332330598750369342131704132708526332820180389145262216543004801794132497910088855366642381619200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (237127865660557792116736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (109968012603443557210596293951289447090874768998948888707616626309672250997168989035341248206887570236924269601426672286656958671015233557563 : Int) * 240633851936610135804025 * (93852224153127964413041874176172590731460433454332330598750369342131704132708526332820180389145262216543004801794132497910088855366642381619200000000000 : Int) = (109968012603443557210596293951289447090874768998948888707616626309672250997168989035341248206887570236924269601426672286656958671015233557563 : Int) * 95239849386211593268407297476544714552116872122965304646998796843947093320196924056322207562687965079537523982034429873105765892729156859363575439453125 * (237127865660557792116736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G004082P03LogY) * q11EdgeS003G004082P03LogP6) / ((1 : Rat) - (q11EdgeS003G004082P03LogY ^ 2))) = N3.frac (109968012603443557210596293951289447090874768998948888707616626309672250997168989035341248206887570236924269601426672286656958671015233557563) (93852224153127964413041874176172590731460433454332330598750369342131704132708526332820180389145262216543004801794132497910088855366642381619200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (93852224153127964413041874176172590731460433454332330598750369342131704132708526332820180389145262216543004801794132497910088855366642381619200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (46926112076563982206520937088086295365730216727166165299375184671065852066354263166410090194572631108271502400897066248955044427683321190809600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (109968012603443557210596293951289447090874768998948888707616626309672250997168989035341248206887570236924269601426672286656958671015233557563 : Int) * (46926112076563982206520937088086295365730216727166165299375184671065852066354263166410090194572631108271502400897066248955044427683321190809600000000000 : Int) = (109968012603443557210596293951289447090874768998948888707616626309672250997168989035341248206887570236924269601426672286656958671015233557563 : Int) * 1 * 93852224153127964413041874176172590731460433454332330598750369342131704132708526332820180389145262216543004801794132497910088855366642381619200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G004082P03LogY) * q11EdgeS003G004082P03LogP6) / ((1 : Rat) - (q11EdgeS003G004082P03LogY ^ 2)))) = N3.frac (109968012603443557210596293951289447090874768998948888707616626309672250997168989035341248206887570236924269601426672286656958671015233557563) (46926112076563982206520937088086295365730216727166165299375184671065852066354263166410090194572631108271502400897066248955044427683321190809600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G004082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G004082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G004082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G004082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((862666149845 : Int) * 274877906944 - (215666537461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G004082P03LogUp - q11EdgeS003G004082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (862666149844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (215666537461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (862666149844 : Int) = (1 : Int) * 1099511627776 * (215666537461 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G004082P03LogUp - q11EdgeS003G004082P03LogDown) / q11EdgeS003G004082P03LogDown) = N3.frac (1) (862666149844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (46926112076563982206520937088086295365730216727166165299375184671065852066354263166410090194572631108271502400897066248955044427683321190809600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (103237446568440760854346061593789849804606476799765563658625406276344874545979378966102198428059788438197305281973545747701097740903306619781120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1056170499608499074105896995131691454061479127923061304071280853509935771680131076827270898721433628886891195985484272576778738584 : Int) * 46926112076563982206520937088086295365730216727166165299375184671065852066354263166410090194572631108271502400897066248955044427683321190809600000000000 - (109968012603443557210596293951289447090874768998948888707616626309672250997168989035341248206887570236924269601426672286656958671015233557563 : Int) * 4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375) * (103237446568440760854346061593789849804606476799765563658625406276344874545979378966102198428059788438197305281973545747701097740903306619781120000000000 : Int) = (-25044745634822767089470402889185994800572333992626987479277926053494876720291339980831881637167850524749647894176433274459186344672810232587742449360821 : Int) * 4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375 * 46926112076563982206520937088086295365730216727166165299375184671065852066354263166410090194572631108271502400897066248955044427683321190809600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P03LogY) * q11EdgeS003G004082P03LogP6) / ((1 : Rat) - (q11EdgeS003G004082P03LogY ^ 2))))) = N3.frac (-25044745634822767089470402889185994800572333992626987479277926053494876720291339980831881637167850524749647894176433274459186344672810232587742449360821) (103237446568440760854346061593789849804606476799765563658625406276344874545979378966102198428059788438197305281973545747701097740903306619781120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G004082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (103237446568440760854346061593789849804606476799765563658625406276344874545979378966102198428059788438197305281973545747701097740903306619781120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5040890945724646526091116288759270009990550624988552913018818665837152077440399363579208907620106857333852796971364538461967663130044268544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25044745634822767089470402889185994800572333992626987479277926053494876720291339980831881637167850524749647894176433274459186344672810232587742449360821 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 103237446568440760854346061593789849804606476799765563658625406276344874545979378966102198428059788438197305281973545747701097740903306619781120000000000) * (5040890945724646526091116288759270009990550624988552913018818665837152077440399363579208907620106857333852796971364538461967663130044268544000000000000000000000 : Int) = (5765270722628059648505442245807661057883824318524781446778777393158762286831931783548787535361498732246299975069609445332099581619159014730801371372358702267071 : Int) * 103237446568440760854346061593789849804606476799765563658625406276344874545979378966102198428059788438197305281973545747701097740903306619781120000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P03LogY) * q11EdgeS003G004082P03LogP6) / ((1 : Rat) - (q11EdgeS003G004082P03LogY ^ 2))))) + ((q11EdgeS003G004082P03LogK : Rat) * L2.lo)) = N3.frac (5765270722628059648505442245807661057883824318524781446778777393158762286831931783548787535361498732246299975069609445332099581619159014730801371372358702267071) (5040890945724646526091116288759270009990550624988552913018818665837152077440399363579208907620106857333852796971364538461967663130044268544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (46926112076563982206520937088086295365730216727166165299375184671065852066354263166410090194572631108271502400897066248955044427683321190809600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (516187232842203804271730307968949249023032383998827818293127031381724372729896894830510992140298942190986526409867728738505488704516533098905600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1056170499608499074105896995131691454061479127923061304071280853509935771680131076827270898721433628886891195985484272576778738584 : Int) * 46926112076563982206520937088086295365730216727166165299375184671065852066354263166410090194572631108271502400897066248955044427683321190809600000000000 + (109968012603443557210596293951289447090874768998948888707616626309672250997168989035341248206887570236924269601426672286656958671015233557563 : Int) * 4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375) * (516187232842203804271730307968949249023032383998827818293127031381724372729896894830510992140298942190986526409867728738505488704516533098905600000000000 : Int) = (-125223728171694539170076256187296855535933302127135692478412754715906817822643910382221690427061745163196712925669832441064544933057598072176377108537719 : Int) * 4353661526908963494041065453443366440091964807722796565914357687670109079232938114868539283550910143761586715511397682934130859375 * 46926112076563982206520937088086295365730216727166165299375184671065852066354263166410090194572631108271502400897066248955044427683321190809600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P03LogY) * q11EdgeS003G004082P03LogP6) / ((1 : Rat) - (q11EdgeS003G004082P03LogY ^ 2))))) = N3.frac (-125223728171694539170076256187296855535933302127135692478412754715906817822643910382221690427061745163196712925669832441064544933057598072176377108537719) (516187232842203804271730307968949249023032383998827818293127031381724372729896894830510992140298942190986526409867728738505488704516533098905600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (516187232842203804271730307968949249023032383998827818293127031381724372729896894830510992140298942190986526409867728738505488704516533098905600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (862666149844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (516187232842203804271730307968949249023032383998827818293127031381724372729896894830510992140298942190986526409867728738505488704516533098905600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-125223728171694539170076256187296855535933302127135692478412754715906817822643910382221690427061745163196712925669832441064544933057598072176377108537719 : Int) * 862666149844 + (1 : Int) * 516187232842203804271730307968949249023032383998827818293127031381724372729896894830510992140298942190986526409867728738505488704516533098905600000000000) * (516187232842203804271730307968949249023032383998827818293127031381724372729896894830510992140298942190986526409867728738505488704516533098905600000000000 : Int) = (-125223728171096176486046578677659598991820192704788846651803079852410393035271452752395829884042472601208155171478130893410480646227125452553977108537719 : Int) * 516187232842203804271730307968949249023032383998827818293127031381724372729896894830510992140298942190986526409867728738505488704516533098905600000000000 * 862666149844 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P03LogY) * q11EdgeS003G004082P03LogP6) / ((1 : Rat) - (q11EdgeS003G004082P03LogY ^ 2))))) + ((q11EdgeS003G004082P03LogUp - q11EdgeS003G004082P03LogDown) / q11EdgeS003G004082P03LogDown)) = N3.frac (-125223728171096176486046578677659598991820192704788846651803079852410393035271452752395829884042472601208155171478130893410480646227125452553977108537719) (516187232842203804271730307968949249023032383998827818293127031381724372729896894830510992140298942190986526409867728738505488704516533098905600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G004082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (516187232842203804271730307968949249023032383998827818293127031381724372729896894830510992140298942190986526409867728738505488704516533098905600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5040890945724646526091116288759270009990550624988552913018818665837152077440399363579208907620106857333852796971364538461967663130044268544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-125223728171096176486046578677659598991820192704788846651803079852410393035271452752395829884042472601208155171478130893410480646227125452553977108537719 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 516187232842203804271730307968949249023032383998827818293127031381724372729896894830510992140298942190986526409867728738505488704516533098905600000000000) * (5040890945724646526091116288759270009990550624988552913018818665837152077440399363579208907620106857333852796971364538461967663130044268544000000000000000000000 : Int) = (5765270722657528974309522423873625731903208477453336029226361525805848675530872225096903033869863710881076403621217193020258020388267033948201235783251466585409 : Int) * 516187232842203804271730307968949249023032383998827818293127031381724372729896894830510992140298942190986526409867728738505488704516533098905600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P03LogY) * q11EdgeS003G004082P03LogP6) / ((1 : Rat) - (q11EdgeS003G004082P03LogY ^ 2))))) + ((q11EdgeS003G004082P03LogUp - q11EdgeS003G004082P03LogDown) / q11EdgeS003G004082P03LogDown)) + ((q11EdgeS003G004082P03LogK : Rat) * L2.hi)) = N3.frac (5765270722657528974309522423873625731903208477453336029226361525805848675530872225096903033869863710881076403621217193020258020388267033948201235783251466585409) (5040890945724646526091116288759270009990550624988552913018818665837152077440399363579208907620106857333852796971364538461967663130044268544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5040890945724646526091116288759270009990550624988552913018818665837152077440399363579208907620106857333852796971364538461967663130044268544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1257512266196 : Int) * 5040890945724646526091116288759270009990550624988552913018818665837152077440399363579208907620106857333852796971364538461967663130044268544000000000000000000000 ≤ (5765270722628059648505442245807661057883824318524781446778777393158762286831931783548787535361498732246299975069609445332099581619159014730801371372358702267071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 995770304742723421699770199252957385977039333425911251478293999251634646551141746230444469516773274640794065940735469877815204281140943931203742226176693764096 rfl
  have hInt115 : (5765270722628059648505442245807661057883824318524781446778777393158762286831931783548787535361498732246299975069609445332099581619159014730801371372358702267071 : Int) * 1099511627776 < ((1257512266196 : Int)+1) * 5040890945724646526091116288759270009990550624988552913018818665837152077440399363579208907620106857333852796971364538461967663130044268544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4045120640981923104391346089506312624013511291562641661540524666585517430889257617348764438103333582693058731030629068584152458848903324612796257773823306235903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P03LogY) * q11EdgeS003G004082P03LogP6) / ((1 : Rat) - (q11EdgeS003G004082P03LogY ^ 2))))) + ((q11EdgeS003G004082P03LogK : Rat) * L2.lo))) = N3.frac (1257512266196) 1099511627776 := root129_rdn_cert (1257512266196 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5040890945724646526091116288759270009990550624988552913018818665837152077440399363579208907620106857333852796971364538461967663130044268544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1257512266203 : Int)-1) * 5040890945724646526091116288759270009990550624988552913018818665837152077440399363579208907620106857333852796971364538461967663130044268544000000000000000000000 < (5765270722657528974309522423873625731903208477453336029226361525805848675530872225096903033869863710881076403621217193020258020388267033948201235783251466585409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3152291014700320912877822701463630486637468617301821658872440986294177874953398754941268634830625289251673966572734089918793258799289873369598343262322120720383 rfl
  have hInt119 : (5765270722657528974309522423873625731903208477453336029226361525805848675530872225096903033869863710881076403621217193020258020388267033948201235783251466585409 : Int) * 1099511627776 ≤ (1257512266203 : Int) * 5040890945724646526091116288759270009990550624988552913018818665837152077440399363579208907620106857333852796971364538461967663130044268544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1888599931024325613213293587295639523353082007686731254146377679542974202487000608637940272789481568082178830398630448543174404330754395174401656737677879279616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P03LogY) * q11EdgeS003G004082P03LogP6) / ((1 : Rat) - (q11EdgeS003G004082P03LogY ^ 2))))) + ((q11EdgeS003G004082P03LogUp - q11EdgeS003G004082P03LogDown) / q11EdgeS003G004082P03LogDown)) + ((q11EdgeS003G004082P03LogK : Rat) * L2.hi))) = N3.frac (1257512266203) 1099511627776 := root129_rup_cert (1257512266203 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G004082P03LogPositive.lo = N3.frac (314378066549) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G004082P03LogPositive.hi = N3.frac (1257512266203) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1257512266196 : Int) * 274877906944 = (314378066549 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P03LogY) * q11EdgeS003G004082P03LogP6) / ((1 : Rat) - (q11EdgeS003G004082P03LogY ^ 2))))) + ((q11EdgeS003G004082P03LogK : Rat) * L2.lo))) = q11EdgeS003G004082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1257512266203 : Int) * 1099511627776 = (1257512266203 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G004082P03LogY * q11EdgeS003G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P03LogY) * q11EdgeS003G004082P03LogP6) / ((1 : Rat) - (q11EdgeS003G004082P03LogY ^ 2))))) + ((q11EdgeS003G004082P03LogUp - q11EdgeS003G004082P03LogDown) / q11EdgeS003G004082P03LogDown)) + ((q11EdgeS003G004082P03LogK : Rat) * L2.hi))) = q11EdgeS003G004082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G004082P03LogValue : QI := ⟨((314378066549 : Rat) / 274877906944), ((1257512266203 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082P03LogValue_exact : logI q11EdgeS003G004082P03LogArgument = q11EdgeS003G004082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082P03LogArgument q11EdgeS003G004082P03LogK q11EdgeS003G004082P03LogPositive q11EdgeS003G004082P03LogValue q11EdgeS003G004082P03LogK_exact q11EdgeS003G004082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P03LogArgument = N3.frac (312129754706154372723953814453565501766241) (99456288720814407053352433823072626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99456288720814407053352433823072626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99456288720814407053352433823072626562499 rfl
  have hInt7 : (0 : Int) * 99456288720814407053352433823072626562500 < (312129754706154372723953814453565501766241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312129754706154372723953814453565501766240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P03LogPositive.lo = N3.frac (314378066549) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G004082P03LogPositive.hi = N3.frac (1257512266203) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G004082P03LogValue.lo = N3.frac (314378066549) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G004082P03LogValue.hi = N3.frac (1257512266203) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (314378066549 : Int) * 274877906944 = (314378066549 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G004082P03LogPositive.lo = q11EdgeS003G004082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1257512266203 : Int) * 1099511627776 = (1257512266203 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G004082P03LogPositive.hi = q11EdgeS003G004082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082P03AtanMagnitude : Rat := ((184821690129128906693 : Rat) / 22847903931250000000)
def q11EdgeS003G004082P03AtanReduced : Rat := ((22847903931250000000 : Rat) / 184821690129128906693)
def q11EdgeS003G004082P03AtanRatio : Rat := ((22847903931250000000 : Rat) / 184821690129128906693)
def q11EdgeS003G004082P03AtanDown : Rat := ((135923094443 : Rat) / 1099511627776)
def q11EdgeS003G004082P03AtanUp : Rat := ((33980773611 : Rat) / 274877906944)
def q11EdgeS003G004082P03AtanIndex : Nat := 0
theorem q11EdgeS003G004082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082P03AtanArgument = q11EdgeS003G004082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082P03AtanArgument = N3.frac (184821690129128906693) (22847903931250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22847903931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22847903931249999999 rfl
  have hInt5 : (0 : Int) * 22847903931250000000 ≤ (184821690129128906693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184821690129128906693 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082P03AtanMagnitude = N3.frac (184821690129128906693) (22847903931250000000) := rfl
  have hInt8 : (22847903931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22847903931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (184821690129128906693 : Int) * 22847903931250000000 = (184821690129128906693 : Int) * 22847903931250000000 := rfl
  have hBridge11 : q11EdgeS003G004082P03AtanArgument = q11EdgeS003G004082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082P03AtanMagnitude = q11EdgeS003G004082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G004082P03AtanMagnitude = N3.frac (184821690129128906693) (22847903931250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22847903931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22847903931249999999 rfl
  have hInt5 : (1 : Int) * 22847903931250000000 < (184821690129128906693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161973786197878906692 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22847903931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (184821690129128906693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (184821690129128906693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22847903931250000000 * (184821690129128906693 : Int) = (22847903931250000000 : Int) * 1 * (184821690129128906693 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082P03AtanMagnitude) = N3.frac (22847903931250000000) (184821690129128906693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082P03AtanReduced = N3.frac (22847903931250000000) (184821690129128906693) := rfl
  have hInt14 : (184821690129128906693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (184821690129128906693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22847903931250000000 : Int) * 184821690129128906693 = (22847903931250000000 : Int) * 184821690129128906693 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082P03AtanMagnitude) = q11EdgeS003G004082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082P03AtanIndex_exact : atIdx q11EdgeS003G004082P03AtanReduced = q11EdgeS003G004082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G004082P03AtanReduced = N3.frac (22847903931250000000) (184821690129128906693) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (184821690129128906693 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184821690129128906692 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (22847903931250000000 : Int) * 8 < (1 : Int) * 184821690129128906693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2038458679128906692 rfl
  have hBridge13 : q11EdgeS003G004082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G004082P03AtanIndex]
theorem q11EdgeS003G004082P03AtanRatio_exact : (q11EdgeS003G004082P03AtanReduced - (q11EdgeS003G004082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082P03AtanReduced * ((q11EdgeS003G004082P03AtanIndex : Rat) / 4)) = q11EdgeS003G004082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G004082P03AtanReduced = N3.frac (22847903931250000000) (184821690129128906693) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G004082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G004082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G004082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (184821690129128906693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (184821690129128906693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22847903931250000000 : Int) * 1 - (0 : Int) * 184821690129128906693) * (184821690129128906693 : Int) = (22847903931250000000 : Int) * 184821690129128906693 * 1 := rfl
  have hBridge16 : (q11EdgeS003G004082P03AtanReduced - ((q11EdgeS003G004082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (22847903931250000000) (184821690129128906693) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (184821690129128906693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22847903931250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 184821690129128906693 * 1 := rfl
  have hBridge22 : (q11EdgeS003G004082P03AtanReduced * ((q11EdgeS003G004082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082P03AtanReduced * ((q11EdgeS003G004082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (184821690129128906693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184821690129128906693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (22847903931250000000 : Int) * 1 * (184821690129128906693 : Int) = (22847903931250000000 : Int) * 184821690129128906693 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082P03AtanReduced - ((q11EdgeS003G004082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P03AtanReduced * ((q11EdgeS003G004082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (22847903931250000000) (184821690129128906693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082P03AtanRatio = N3.frac (22847903931250000000) (184821690129128906693) := rfl
  have hInt35 : (184821690129128906693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (184821690129128906693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (22847903931250000000 : Int) * 184821690129128906693 = (22847903931250000000 : Int) * 184821690129128906693 := rfl
  have hBridge38 : ((q11EdgeS003G004082P03AtanReduced - ((q11EdgeS003G004082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P03AtanReduced * ((q11EdgeS003G004082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082P03AtanDown_exact : rdn q11EdgeS003G004082P03AtanRatio = q11EdgeS003G004082P03AtanDown := by
  have hBridge1 : q11EdgeS003G004082P03AtanRatio = N3.frac (22847903931250000000) (184821690129128906693) := rfl
  have hInt2 : 0 < (184821690129128906693 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (135923094443 : Int) * 184821690129128906693 ≤ (22847903931250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181887844646026193001 rfl
  have hInt4 : (22847903931250000000 : Int) * 1099511627776 < ((135923094443 : Int)+1) * 184821690129128906693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2933845483102713691 rfl
  have hBridge5 : (rdn q11EdgeS003G004082P03AtanRatio) = N3.frac (135923094443) 1099511627776 := root129_rdn_cert (135923094443 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135923094443 : Int) * 1099511627776 = (135923094443 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082P03AtanRatio) = q11EdgeS003G004082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082P03AtanUp_exact : rup q11EdgeS003G004082P03AtanRatio = q11EdgeS003G004082P03AtanUp := by
  have hBridge1 : q11EdgeS003G004082P03AtanRatio = N3.frac (22847903931250000000) (184821690129128906693) := rfl
  have hInt2 : 0 < (184821690129128906693 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((135923094444 : Int)-1) * 184821690129128906693 < (22847903931250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181887844646026193000 rfl
  have hInt4 : (22847903931250000000 : Int) * 1099511627776 ≤ (135923094444 : Int) * 184821690129128906693 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2933845483102713692 rfl
  have hBridge5 : (rup q11EdgeS003G004082P03AtanRatio) = N3.frac (135923094444) 1099511627776 := root129_rup_cert (135923094444 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P03AtanUp = N3.frac (33980773611) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135923094444 : Int) * 274877906944 = (33980773611 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082P03AtanRatio) = q11EdgeS003G004082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082P03AtanH0 : Rat := ((8902330008137751419003180253780460072282819158522575879216148471438138081987189690805888434956269759112402390845079621446333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G004082P03AtanH1 : Rat := ((2444687700758120542765350048569496154072106083023866797872222882029367255594077950059381543776849243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G004082P03AtanH2 : Rat := ((1211216217829709104964399649282084443027980747748972309118973260560275147213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G004082P03AtanH3 : Rat := ((142990370011501101579197939064494533448948612708239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G004082P03AtanH4 : Rat := ((13131908227334274644445695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G004082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P03AtanP1 : Rat := ((18475087602960697480249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G004082P03AtanP2 : Rat := ((341328861937072050618164819194352777745102001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G004082P03AtanP3 : Rat := ((6306080625706283324155577211319792957161388878690605018362187878249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G004082P03AtanP4 : Rat := ((116505391991256793302969115341491191622634384079482801464013515386642653640390545894204001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G004082P03AtanP5 : Rat := ((2152447323255744910871383758599358157698378008839852158360570755985807239158387729232130386946738978294274276249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G004082P03AtanP6 : Rat := ((39766652857908149797934996009970806248257170674236113548887081235867839056206020099311151506813828474564651285730244966114512447306001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G004082P03AtanH6_exact : hsum (-q11EdgeS003G004082P03AtanDown ^ 2) 6 0 = q11EdgeS003G004082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135923094443 : Int) * (135923094443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03AtanDown ^ 2) = (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) := pow_two q11EdgeS003G004082P03AtanDown
  have hBridge8 : (q11EdgeS003G004082P03AtanDown ^ 2) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P03AtanDown ^ 2)) = N3.frac (-18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082P03AtanH5_exact : hsum (-q11EdgeS003G004082P03AtanDown ^ 2) 5 1 = q11EdgeS003G004082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135923094443 : Int) * (135923094443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03AtanDown ^ 2) = (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) := pow_two q11EdgeS003G004082P03AtanDown
  have hBridge8 : (q11EdgeS003G004082P03AtanDown ^ 2) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P03AtanDown ^ 2)) = N3.frac (-18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18475087602960697480249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH6)) = q11EdgeS003G004082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P03AtanDown ^ 2) 5 0 q11EdgeS003G004082P03AtanH6 q11EdgeS003G004082P03AtanH5 q11EdgeS003G004082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_32a4005759ef25bf : q11EdgeS003G004082P03AtanH4 = N3.frac (13131908227334274644445695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanH4_exact : hsum (-q11EdgeS003G004082P03AtanDown ^ 2) 4 2 = q11EdgeS003G004082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135923094443 : Int) * (135923094443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03AtanDown ^ 2) = (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) := pow_two q11EdgeS003G004082P03AtanDown
  have hBridge8 : (q11EdgeS003G004082P03AtanDown ^ 2) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P03AtanDown ^ 2)) = N3.frac (-18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P03AtanH4 = N3.frac (13131908227334274644445695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_32a4005759ef25bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18475087602960697480249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18475087602960697480249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH5) = N3.frac (-18475087602960697480249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18475087602960697480249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13131908227334274644445695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH5)) = N3.frac (13131908227334274644445695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13131908227334274644445695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13131908227334274644445695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH5)) = q11EdgeS003G004082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P03AtanDown ^ 2) 4 1 q11EdgeS003G004082P03AtanH5 q11EdgeS003G004082P03AtanH4 q11EdgeS003G004082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_179aa678701e1e0e : q11EdgeS003G004082P03AtanH3 = N3.frac (142990370011501101579197939064494533448948612708239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanH3_exact : hsum (-q11EdgeS003G004082P03AtanDown ^ 2) 3 3 = q11EdgeS003G004082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135923094443 : Int) * (135923094443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03AtanDown ^ 2) = (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) := pow_two q11EdgeS003G004082P03AtanDown
  have hBridge8 : (q11EdgeS003G004082P03AtanDown ^ 2) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P03AtanDown ^ 2)) = N3.frac (-18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P03AtanH3 = N3.frac (142990370011501101579197939064494533448948612708239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_179aa678701e1e0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P03AtanH4 = N3.frac (13131908227334274644445695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_32a4005759ef25bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18475087602960697480249 : Int) * (13131908227334274644445695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-242613154894041046138122767773926499569815578055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH4) = N3.frac (-242613154894041046138122767773926499569815578055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-242613154894041046138122767773926499569815578055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142990370011501101579197939064494533448948612708239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH4)) = N3.frac (142990370011501101579197939064494533448948612708239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142990370011501101579197939064494533448948612708239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142990370011501101579197939064494533448948612708239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH4)) = q11EdgeS003G004082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P03AtanDown ^ 2) 3 2 q11EdgeS003G004082P03AtanH4 q11EdgeS003G004082P03AtanH3 q11EdgeS003G004082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c90033d01d393142 : q11EdgeS003G004082P03AtanH2 = N3.frac (1211216217829709104964399649282084443027980747748972309118973260560275147213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanH2_exact : hsum (-q11EdgeS003G004082P03AtanDown ^ 2) 2 4 = q11EdgeS003G004082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135923094443 : Int) * (135923094443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03AtanDown ^ 2) = (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) := pow_two q11EdgeS003G004082P03AtanDown
  have hBridge8 : (q11EdgeS003G004082P03AtanDown ^ 2) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P03AtanDown ^ 2)) = N3.frac (-18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P03AtanH2 = N3.frac (1211216217829709104964399649282084443027980747748972309118973260560275147213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c90033d01d393142
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P03AtanH3 = N3.frac (142990370011501101579197939064494533448948612708239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_179aa678701e1e0e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-18475087602960697480249 : Int) * (142990370011501101579197939064494533448948612708239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2641759612342247087365103746551617688093118557166325771859967387102071511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH3) = N3.frac (-2641759612342247087365103746551617688093118557166325771859967387102071511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2641759612342247087365103746551617688093118557166325771859967387102071511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211216217829709104964399649282084443027980747748972309118973260560275147213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH3)) = N3.frac (1211216217829709104964399649282084443027980747748972309118973260560275147213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211216217829709104964399649282084443027980747748972309118973260560275147213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211216217829709104964399649282084443027980747748972309118973260560275147213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH3)) = q11EdgeS003G004082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P03AtanDown ^ 2) 2 3 q11EdgeS003G004082P03AtanH3 q11EdgeS003G004082P03AtanH2 q11EdgeS003G004082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ef33c99b1dd0113 : q11EdgeS003G004082P03AtanH1 = N3.frac (2444687700758120542765350048569496154072106083023866797872222882029367255594077950059381543776849243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanH1_exact : hsum (-q11EdgeS003G004082P03AtanDown ^ 2) 1 5 = q11EdgeS003G004082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135923094443 : Int) * (135923094443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03AtanDown ^ 2) = (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) := pow_two q11EdgeS003G004082P03AtanDown
  have hBridge8 : (q11EdgeS003G004082P03AtanDown ^ 2) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P03AtanDown ^ 2)) = N3.frac (-18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P03AtanH1 = N3.frac (2444687700758120542765350048569496154072106083023866797872222882029367255594077950059381543776849243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ef33c99b1dd0113
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P03AtanH2 = N3.frac (1211216217829709104964399649282084443027980747748972309118973260560275147213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c90033d01d393142
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18475087602960697480249 : Int) * (1211216217829709104964399649282084443027980747748972309118973260560275147213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-22377325730530602400900022056336538294017640298067151416610175005296527682561885217139666634896037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH2) = N3.frac (-22377325730530602400900022056336538294017640298067151416610175005296527682561885217139666634896037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-22377325730530602400900022056336538294017640298067151416610175005296527682561885217139666634896037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2444687700758120542765350048569496154072106083023866797872222882029367255594077950059381543776849243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH2)) = N3.frac (2444687700758120542765350048569496154072106083023866797872222882029367255594077950059381543776849243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2444687700758120542765350048569496154072106083023866797872222882029367255594077950059381543776849243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2444687700758120542765350048569496154072106083023866797872222882029367255594077950059381543776849243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH2)) = q11EdgeS003G004082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P03AtanDown ^ 2) 1 4 q11EdgeS003G004082P03AtanH2 q11EdgeS003G004082P03AtanH1 q11EdgeS003G004082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_814fc164e7188d74 : q11EdgeS003G004082P03AtanH0 = N3.frac (8902330008137751419003180253780460072282819158522575879216148471438138081987189690805888434956269759112402390845079621446333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanH0_exact : hsum (-q11EdgeS003G004082P03AtanDown ^ 2) 0 6 = q11EdgeS003G004082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135923094443 : Int) * (135923094443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P03AtanDown ^ 2) = (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) := pow_two q11EdgeS003G004082P03AtanDown
  have hBridge8 : (q11EdgeS003G004082P03AtanDown ^ 2) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P03AtanDown ^ 2)) = N3.frac (-18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P03AtanH0 = N3.frac (8902330008137751419003180253780460072282819158522575879216148471438138081987189690805888434956269759112402390845079621446333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_814fc164e7188d74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P03AtanH1 = N3.frac (2444687700758120542765350048569496154072106083023866797872222882029367255594077950059381543776849243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ef33c99b1dd0113
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18475087602960697480249 : Int) * (2444687700758120542765350048569496154072106083023866797872222882029367255594077950059381543776849243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-45165819433386844154579677209976072269611413630683592742086198975205928301165048585832714159407826813002100040490443101507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH1) = N3.frac (-45165819433386844154579677209976072269611413630683592742086198975205928301165048585832714159407826813002100040490443101507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-45165819433386844154579677209976072269611413630683592742086198975205928301165048585832714159407826813002100040490443101507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8902330008137751419003180253780460072282819158522575879216148471438138081987189690805888434956269759112402390845079621446333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH1)) = N3.frac (8902330008137751419003180253780460072282819158522575879216148471438138081987189690805888434956269759112402390845079621446333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8902330008137751419003180253780460072282819158522575879216148471438138081987189690805888434956269759112402390845079621446333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8902330008137751419003180253780460072282819158522575879216148471438138081987189690805888434956269759112402390845079621446333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P03AtanDown ^ 2)) * q11EdgeS003G004082P03AtanH1)) = q11EdgeS003G004082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P03AtanDown ^ 2) 0 5 q11EdgeS003G004082P03AtanH1 q11EdgeS003G004082P03AtanH0 q11EdgeS003G004082P03AtanH1_exact hBridge33
theorem q11EdgeS003G004082P03AtanP0_exact : (q11EdgeS003G004082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G004082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_caae7768b9612c22 : q11EdgeS003G004082P03AtanP1 = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanP1_exact : (q11EdgeS003G004082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G004082P03AtanP1 = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_caae7768b9612c22
  have hBridge2 : q11EdgeS003G004082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135923094443 : Int) * (135923094443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P03AtanDown ^ 2) = (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) := pow_two q11EdgeS003G004082P03AtanDown
  have hBridge10 : (q11EdgeS003G004082P03AtanDown ^ 2) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18475087602960697480249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P03AtanP0 * (q11EdgeS003G004082P03AtanDown ^ 2)) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18475087602960697480249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18475087602960697480249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P03AtanP0 * (q11EdgeS003G004082P03AtanDown ^ 2)) = q11EdgeS003G004082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P03AtanDown ^ 2) 0 q11EdgeS003G004082P03AtanP0 q11EdgeS003G004082P03AtanP1 q11EdgeS003G004082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e42fc8e812bbdee : q11EdgeS003G004082P03AtanP2 = N3.frac (341328861937072050618164819194352777745102001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanP2_exact : (q11EdgeS003G004082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G004082P03AtanP2 = N3.frac (341328861937072050618164819194352777745102001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e42fc8e812bbdee
  have hBridge2 : q11EdgeS003G004082P03AtanP1 = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_caae7768b9612c22
  have hBridge3 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135923094443 : Int) * (135923094443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P03AtanDown ^ 2) = (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) := pow_two q11EdgeS003G004082P03AtanDown
  have hBridge10 : (q11EdgeS003G004082P03AtanDown ^ 2) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18475087602960697480249 : Int) * (18475087602960697480249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (341328861937072050618164819194352777745102001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P03AtanP1 * (q11EdgeS003G004082P03AtanDown ^ 2)) = N3.frac (341328861937072050618164819194352777745102001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (341328861937072050618164819194352777745102001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (341328861937072050618164819194352777745102001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P03AtanP1 * (q11EdgeS003G004082P03AtanDown ^ 2)) = q11EdgeS003G004082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P03AtanDown ^ 2) 1 q11EdgeS003G004082P03AtanP1 q11EdgeS003G004082P03AtanP2 q11EdgeS003G004082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d5846ecb50789b20 : q11EdgeS003G004082P03AtanP3 = N3.frac (6306080625706283324155577211319792957161388878690605018362187878249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanP3_exact : (q11EdgeS003G004082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G004082P03AtanP3 = N3.frac (6306080625706283324155577211319792957161388878690605018362187878249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5846ecb50789b20
  have hBridge2 : q11EdgeS003G004082P03AtanP2 = N3.frac (341328861937072050618164819194352777745102001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e42fc8e812bbdee
  have hBridge3 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135923094443 : Int) * (135923094443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P03AtanDown ^ 2) = (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) := pow_two q11EdgeS003G004082P03AtanDown
  have hBridge10 : (q11EdgeS003G004082P03AtanDown ^ 2) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (341328861937072050618164819194352777745102001 : Int) * (18475087602960697480249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6306080625706283324155577211319792957161388878690605018362187878249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P03AtanP2 * (q11EdgeS003G004082P03AtanDown ^ 2)) = N3.frac (6306080625706283324155577211319792957161388878690605018362187878249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6306080625706283324155577211319792957161388878690605018362187878249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6306080625706283324155577211319792957161388878690605018362187878249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P03AtanP2 * (q11EdgeS003G004082P03AtanDown ^ 2)) = q11EdgeS003G004082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P03AtanDown ^ 2) 2 q11EdgeS003G004082P03AtanP2 q11EdgeS003G004082P03AtanP3 q11EdgeS003G004082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f95a4aa86a1328a5 : q11EdgeS003G004082P03AtanP4 = N3.frac (116505391991256793302969115341491191622634384079482801464013515386642653640390545894204001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanP4_exact : (q11EdgeS003G004082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G004082P03AtanP4 = N3.frac (116505391991256793302969115341491191622634384079482801464013515386642653640390545894204001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f95a4aa86a1328a5
  have hBridge2 : q11EdgeS003G004082P03AtanP3 = N3.frac (6306080625706283324155577211319792957161388878690605018362187878249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5846ecb50789b20
  have hBridge3 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135923094443 : Int) * (135923094443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P03AtanDown ^ 2) = (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) := pow_two q11EdgeS003G004082P03AtanDown
  have hBridge10 : (q11EdgeS003G004082P03AtanDown ^ 2) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6306080625706283324155577211319792957161388878690605018362187878249 : Int) * (18475087602960697480249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (116505391991256793302969115341491191622634384079482801464013515386642653640390545894204001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P03AtanP3 * (q11EdgeS003G004082P03AtanDown ^ 2)) = N3.frac (116505391991256793302969115341491191622634384079482801464013515386642653640390545894204001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116505391991256793302969115341491191622634384079482801464013515386642653640390545894204001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (116505391991256793302969115341491191622634384079482801464013515386642653640390545894204001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P03AtanP3 * (q11EdgeS003G004082P03AtanDown ^ 2)) = q11EdgeS003G004082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P03AtanDown ^ 2) 3 q11EdgeS003G004082P03AtanP3 q11EdgeS003G004082P03AtanP4 q11EdgeS003G004082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be476d82fe59389c : q11EdgeS003G004082P03AtanP5 = N3.frac (2152447323255744910871383758599358157698378008839852158360570755985807239158387729232130386946738978294274276249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanP5_exact : (q11EdgeS003G004082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G004082P03AtanP5 = N3.frac (2152447323255744910871383758599358157698378008839852158360570755985807239158387729232130386946738978294274276249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_be476d82fe59389c
  have hBridge2 : q11EdgeS003G004082P03AtanP4 = N3.frac (116505391991256793302969115341491191622634384079482801464013515386642653640390545894204001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f95a4aa86a1328a5
  have hBridge3 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135923094443 : Int) * (135923094443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P03AtanDown ^ 2) = (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) := pow_two q11EdgeS003G004082P03AtanDown
  have hBridge10 : (q11EdgeS003G004082P03AtanDown ^ 2) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116505391991256793302969115341491191622634384079482801464013515386642653640390545894204001 : Int) * (18475087602960697480249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2152447323255744910871383758599358157698378008839852158360570755985807239158387729232130386946738978294274276249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P03AtanP4 * (q11EdgeS003G004082P03AtanDown ^ 2)) = N3.frac (2152447323255744910871383758599358157698378008839852158360570755985807239158387729232130386946738978294274276249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2152447323255744910871383758599358157698378008839852158360570755985807239158387729232130386946738978294274276249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2152447323255744910871383758599358157698378008839852158360570755985807239158387729232130386946738978294274276249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P03AtanP4 * (q11EdgeS003G004082P03AtanDown ^ 2)) = q11EdgeS003G004082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P03AtanDown ^ 2) 4 q11EdgeS003G004082P03AtanP4 q11EdgeS003G004082P03AtanP5 q11EdgeS003G004082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6dc254225721305a : q11EdgeS003G004082P03AtanP6 = N3.frac (39766652857908149797934996009970806248257170674236113548887081235867839056206020099311151506813828474564651285730244966114512447306001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanP6_exact : (q11EdgeS003G004082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G004082P03AtanP6 = N3.frac (39766652857908149797934996009970806248257170674236113548887081235867839056206020099311151506813828474564651285730244966114512447306001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6dc254225721305a
  have hBridge2 : q11EdgeS003G004082P03AtanP5 = N3.frac (2152447323255744910871383758599358157698378008839852158360570755985807239158387729232130386946738978294274276249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_be476d82fe59389c
  have hBridge3 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135923094443 : Int) * (135923094443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18475087602960697480249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P03AtanDown ^ 2) = (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanDown) := pow_two q11EdgeS003G004082P03AtanDown
  have hBridge10 : (q11EdgeS003G004082P03AtanDown ^ 2) = N3.frac (18475087602960697480249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2152447323255744910871383758599358157698378008839852158360570755985807239158387729232130386946738978294274276249 : Int) * (18475087602960697480249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39766652857908149797934996009970806248257170674236113548887081235867839056206020099311151506813828474564651285730244966114512447306001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P03AtanP5 * (q11EdgeS003G004082P03AtanDown ^ 2)) = N3.frac (39766652857908149797934996009970806248257170674236113548887081235867839056206020099311151506813828474564651285730244966114512447306001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39766652857908149797934996009970806248257170674236113548887081235867839056206020099311151506813828474564651285730244966114512447306001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39766652857908149797934996009970806248257170674236113548887081235867839056206020099311151506813828474564651285730244966114512447306001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P03AtanP5 * (q11EdgeS003G004082P03AtanDown ^ 2)) = q11EdgeS003G004082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P03AtanDown ^ 2) 5 q11EdgeS003G004082P03AtanP5 q11EdgeS003G004082P03AtanP6 q11EdgeS003G004082P03AtanP5_exact hBridge19
def q11EdgeS003G004082P03AtanSeries : QI := ⟨((19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477 : Rat) / (45045 * 2 ^ 520)), ((19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G004082P03AtanShifted : QI := ⟨((19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477 : Rat) / (45045 * 2 ^ 520)), ((19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G004082P03AtanPositive : QI := ⟨((4269555825353458753434965644470874690174936471457759064642824463269650151256483666217144881604615662861368930217455017319086969455181359290744570020385391419670132292376468057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4269555825356855307339514516322291522428576959970671188598323762002444535156162690817766910280560732059380092900782603788059764546917599679354770598020325710732553953008280999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G004082P03AtanValue : QI := ⟨((1591871854205 : Rat) / 1099511627776), ((1591871854207 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a64f865d9494f722 : q11EdgeS003G004082P03AtanSeries.lo = N3.frac (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c466567ca0be9c9b : q11EdgeS003G004082P03AtanSeries.hi = N3.frac (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanSeries_exact : atser q11EdgeS003G004082P03AtanRatio = q11EdgeS003G004082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082P03AtanRatio q11EdgeS003G004082P03AtanDown q11EdgeS003G004082P03AtanUp q11EdgeS003G004082P03AtanH0 q11EdgeS003G004082P03AtanP6 q11EdgeS003G004082P03AtanSeries
    q11EdgeS003G004082P03AtanDown_exact q11EdgeS003G004082P03AtanUp_exact q11EdgeS003G004082P03AtanH0_exact q11EdgeS003G004082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P03AtanDown = N3.frac (135923094443) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082P03AtanUp = N3.frac (33980773611) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G004082P03AtanH0 = N3.frac (8902330008137751419003180253780460072282819158522575879216148471438138081987189690805888434956269759112402390845079621446333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_814fc164e7188d74
  have hBridge7 : q11EdgeS003G004082P03AtanP6 = N3.frac (39766652857908149797934996009970806248257170674236113548887081235867839056206020099311151506813828474564651285730244966114512447306001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6dc254225721305a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (135923094443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135923094443 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G004082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (135923094443 : Int) * (8902330008137751419003180253780460072282819158522575879216148471438138081987189690805888434956269759112402390845079621446333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1210032242458860544678826534551954182192888235090153869578330309493996130550019661459564742525082517042819930023454755967704608615027519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanH0) = N3.frac (1210032242458860544678826534551954182192888235090153869578330309493996130550019661459564742525082517042819930023454755967704608615027519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (135923094443 : Int) * (39766652857908149797934996009970806248257170674236113548887081235867839056206020099311151506813828474564651285730244966114512447306001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5405206512087445304404109829038090067354713913706165248786650640365477447103014855223825885503737765766653720019673464750708210128072634843652443 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanP6) = N3.frac (5405206512087445304404109829038090067354713913706165248786650640365477447103014855223825885503737765766653720019673464750708210128072634843652443) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5405206512087445304404109829038090067354713913706165248786650640365477447103014855223825885503737765766653720019673464750708210128072634843652443 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5405206512087445304404109829038090067354713913706165248786650640365477447103014855223825885503737765766653720019673464750708210128072634843652443 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanP6) / (13 : Rat)) = N3.frac (5405206512087445304404109829038090067354713913706165248786650640365477447103014855223825885503737765766653720019673464750708210128072634843652443) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1210032242458860544678826534551954182192888235090153869578330309493996130550019661459564742525082517042819930023454755967704608615027519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5405206512087445304404109829038090067354713913706165248786650640365477447103014855223825885503737765766653720019673464750708210128072634843652443 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanH0) - ((q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanP6) / (13 : Rat))) = N3.frac (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1210032242458860544678826534551954182192888235090153869578330309493996130550019661459564742525082517042819930023454755967704608615027519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5405206512087445304404109829038090067354713913706165248786650640365477447103014855223825885503737765766653720019673464750708210128072634843652443 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19016909866189902832893244868428701520272626972007834171955333564368377475221521491516633991123177941286302030549448047111694432798902512688929994566077986060467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanH0) + ((q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanP6) / (13 : Rat))) = N3.frac (19016909866189902832893244868428701520272626972007834171955333564368377475221521491516633991123177941286302030549448047111694432798902512688929994566077986060467) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33980773611 : Int) * 1099511627776 - (135923094443 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G004082P03AtanUp - q11EdgeS003G004082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((19016909866189902832893244868428701520272626972007834171955333564368377475221521491516633991123177941286302030549448047111694432798902512688929994566077986060467 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanH0) + ((q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P03AtanUp - q11EdgeS003G004082P03AtanDown)) = N3.frac (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G004082P03AtanSeries.lo = N3.frac (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a64f865d9494f722
  have hBridge52 : q11EdgeS003G004082P03AtanSeries.hi = N3.frac (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c466567ca0be9c9b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanH0) - ((q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanP6) / (13 : Rat))) = q11EdgeS003G004082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanH0) + ((q11EdgeS003G004082P03AtanDown * q11EdgeS003G004082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P03AtanUp - q11EdgeS003G004082P03AtanDown)) = q11EdgeS003G004082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b3dfc3200ec6fc5a : q11EdgeS003G004082P03AtanShifted.lo = N3.frac (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cccd813ffc81d576 : q11EdgeS003G004082P03AtanShifted.hi = N3.frac (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanShifted_exact : atanS q11EdgeS003G004082P03AtanReduced = q11EdgeS003G004082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082P03AtanReduced q11EdgeS003G004082P03AtanRatio q11EdgeS003G004082P03AtanIndex q11EdgeS003G004082P03AtanSeries q11EdgeS003G004082P03AtanShifted
    q11EdgeS003G004082P03AtanIndex_exact q11EdgeS003G004082P03AtanRatio_exact q11EdgeS003G004082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P03AtanSeries.lo = N3.frac (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a64f865d9494f722
  have hBridge5 : q11EdgeS003G004082P03AtanSeries.hi = N3.frac (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c466567ca0be9c9b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G004082P03AtanSeries.lo) = N3.frac (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G004082P03AtanSeries.hi) = N3.frac (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G004082P03AtanShifted.lo = N3.frac (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3dfc3200ec6fc5a
  have hBridge17 : q11EdgeS003G004082P03AtanShifted.hi = N3.frac (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cccd813ffc81d576
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G004082P03AtanSeries.lo) = q11EdgeS003G004082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G004082P03AtanSeries.hi) = q11EdgeS003G004082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G004082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fbd1fd4a34facfe7 : q11EdgeS003G004082P03AtanPositive.lo = N3.frac (4269555825353458753434965644470874690174936471457759064642824463269650151256483666217144881604615662861368930217455017319086969455181359290744570020385391419670132292376468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e14074f5e5dda3ce : q11EdgeS003G004082P03AtanPositive.hi = N3.frac (4269555825356855307339514516322291522428576959970671188598323762002444535156162690817766910280560732059380092900782603788059764546917599679354770598020325710732553953008280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P03AtanPositive_exact : atanP q11EdgeS003G004082P03AtanMagnitude = q11EdgeS003G004082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082P03AtanMagnitude q11EdgeS003G004082P03AtanReduced q11EdgeS003G004082P03AtanShifted q11EdgeS003G004082P03AtanPositive
    q11EdgeS003G004082P03AtanReduced_exact q11EdgeS003G004082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P03AtanMagnitude = N3.frac (184821690129128906693) (22847903931250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22847903931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22847903931249999999 rfl
  have hInt7 : (1 : Int) * 22847903931250000000 < (184821690129128906693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161973786197878906692 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082P03AtanShifted.lo = N3.frac (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3dfc3200ec6fc5a
  have hBridge24 : q11EdgeS003G004082P03AtanShifted.hi = N3.frac (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cccd813ffc81d576
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (19016909866330521996342228738491285567488660148250279775291677189858828200467846361491770333481497129698797026390342451224058194127227966753403535377699827038387 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4269555825353458753434965644470874690174936471457759064642824463269650151256483666217144881604615662861368930217455017319086969455181359290744570020385391419670132292376468057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P03AtanShifted.hi) = N3.frac (4269555825353458753434965644470874690174936471457759064642824463269650151256483666217144881604615662861368930217455017319086969455181359290744570020385391419670132292376468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (19016909866152444751764478872469181039157393007841066004533349839194285986283788732808210098176476827899761127832685136831958095688180104792742451206611474630477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4269555825356855307339514516322291522428576959970671188598323762002444535156162690817766910280560732059380092900782603788059764546917599679354770598020325710732553953008280999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P03AtanShifted.lo) = N3.frac (4269555825356855307339514516322291522428576959970671188598323762002444535156162690817766910280560732059380092900782603788059764546917599679354770598020325710732553953008280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082P03AtanPositive.lo = N3.frac (4269555825353458753434965644470874690174936471457759064642824463269650151256483666217144881604615662861368930217455017319086969455181359290744570020385391419670132292376468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbd1fd4a34facfe7
  have hBridge46 : q11EdgeS003G004082P03AtanPositive.hi = N3.frac (4269555825356855307339514516322291522428576959970671188598323762002444535156162690817766910280560732059380092900782603788059764546917599679354770598020325710732553953008280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e14074f5e5dda3ce
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4269555825353458753434965644470874690174936471457759064642824463269650151256483666217144881604615662861368930217455017319086969455181359290744570020385391419670132292376468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4269555825353458753434965644470874690174936471457759064642824463269650151256483666217144881604615662861368930217455017319086969455181359290744570020385391419670132292376468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P03AtanShifted.hi) = q11EdgeS003G004082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4269555825356855307339514516322291522428576959970671188598323762002444535156162690817766910280560732059380092900782603788059764546917599679354770598020325710732553953008280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4269555825356855307339514516322291522428576959970671188598323762002444535156162690817766910280560732059380092900782603788059764546917599679354770598020325710732553953008280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P03AtanShifted.lo) = q11EdgeS003G004082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082P03AtanValue_exact : atanI q11EdgeS003G004082P03AtanArgument = q11EdgeS003G004082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082P03AtanArgument q11EdgeS003G004082P03AtanMagnitude q11EdgeS003G004082P03AtanPositive q11EdgeS003G004082P03AtanValue
    q11EdgeS003G004082P03AtanMagnitude_exact q11EdgeS003G004082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P03AtanArgument = N3.frac (184821690129128906693) (22847903931250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22847903931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22847903931249999999 rfl
  have hInt7 : (0 : Int) * 22847903931250000000 ≤ (184821690129128906693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184821690129128906693 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P03AtanPositive.lo = N3.frac (4269555825353458753434965644470874690174936471457759064642824463269650151256483666217144881604615662861368930217455017319086969455181359290744570020385391419670132292376468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbd1fd4a34facfe7
  have hBridge10 : q11EdgeS003G004082P03AtanPositive.hi = N3.frac (4269555825356855307339514516322291522428576959970671188598323762002444535156162690817766910280560732059380092900782603788059764546917599679354770598020325710732553953008280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e14074f5e5dda3ce
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1591871854205 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4269555825353458753434965644470874690174936471457759064642824463269650151256483666217144881604615662861368930217455017319086969455181359290744570020385391419670132292376468057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31502000270504527545646163139432397181751369763477537531525250576218204325996988840840957742046325041061184917891812892625779281379760802276216877905229760112748749737951232 rfl
  have hInt13 : (4269555825353458753434965644470874690174936471457759064642824463269650151256483666217144881604615662861368930217455017319086969455181359290744570020385391419670132292376468057 : Int) * 1099511627776 < ((1591871854205 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2917495598383129683149236434732551679050221449516719531313971942941588732854974317653497068434360730136172628812627055079578047140808389799467453627363608639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G004082P03AtanPositive.lo) = N3.frac (1591871854205) 1099511627776 := root129_rdn_cert (1591871854205 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1591871854207 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4269555825356855307339514516322291522428576959970671188598323762002444535156162690817766910280560732059380092900782603788059764546917599679354770598020325710732553953008280999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 817054914036328937146511608353240347681617554839798205207275171705542289698900733958215980631851613627689985933042994895838868590428057673774609021480199865878453218101428223 rfl
  have hInt17 : (4269555825356855307339514516322291522428576959970671188598323762002444535156162690817766910280560732059380092900782603788059764546917599679354770598020325710732553953008280999 : Int) * 1099511627776 ≤ (1591871854207 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2131942684617305273548370989518743728550355264440398863638222021812264647482070572536122045544555441549543827797475873076364957831760092927969061483788638534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G004082P03AtanPositive.hi) = N3.frac (1591871854207) 1099511627776 := root129_rup_cert (1591871854207 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082P03AtanValue.lo = N3.frac (1591871854205) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G004082P03AtanValue.hi = N3.frac (1591871854207) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1591871854205 : Int) * 1099511627776 = (1591871854205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082P03AtanPositive.lo) = q11EdgeS003G004082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1591871854207 : Int) * 1099511627776 = (1591871854207 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082P03AtanPositive.hi) = q11EdgeS003G004082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082P03 : EV := ⟨⟨((-240838000879 : Rat) / 549755813888), ((-240838000875 : Rat) / 549755813888)⟩, ⟨((314378066549 : Rat) / 549755813888), ((1257512266203 : Rat) / 2199023255552)⟩, ⟨((1591871854205 : Rat) / 1099511627776), ((1591871854207 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G004082P03AtU_exact : edge q11EdgeS003G004082P03U q11EdgeS003G004082Y = q11EdgeS003G004082P03 := by
  refine q11Edge082_exact q11EdgeS003G004082P03U q11EdgeS003G004082Y q11EdgeS003G004082P03LogArgument q11EdgeS003G004082P03AtanArgument q11EdgeS003G004082P03LogValue q11EdgeS003G004082P03AtanValue q11EdgeS003G004082P03
    q11EdgeS003G004082P03LogArgument_exact q11EdgeS003G004082P03AtanArgument_exact q11EdgeS003G004082P03LogValue_exact q11EdgeS003G004082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P03U = N3.frac (554465070387386720079) (315366911264981011250) := rfl
  have hBridge5 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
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
  have hInt17 : 0 < (315366911264981011250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315366911264981011249 rfl
  have hInt18 : (0 : Int) * 315366911264981011250 ≤ (554465070387386720079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 554465070387386720079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082P03LogValue.lo = N3.frac (314378066549) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G004082P03LogValue.hi = N3.frac (1257512266203) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (314378066549 : Int) * (549755813888 : Int) = (314378066549 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.lo) = N3.frac (314378066549) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1257512266203 : Int) * (2199023255552 : Int) = (1257512266203 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.hi) = N3.frac (1257512266203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082P03AtanValue.lo = N3.frac (1591871854205) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G004082P03AtanValue.hi = N3.frac (1591871854207) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((314378066549 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-235377747339 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.lo) - (1 : Rat)) = N3.frac (-235377747339) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315366911264981011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (173374792975824311472609034240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (554465070387386720079 : Int) * (-235377747339 : Int) * (173374792975824311472609034240000 : Int) = (-130508739245943162251238780119781 : Int) * 315366911264981011250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.lo) - (1 : Rat))) = N3.frac (-130508739245943162251238780119781) (173374792975824311472609034240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (1591871854205 : Int) * (4334369824395607786815225856 : Int) = (1363910069840124237877734375 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082P03AtanValue.lo) = N3.frac (1363910069840124237877734375) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (173374792975824311472609034240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (173374792975824311472609034240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130508739245943162251238780119781 : Int) * 4334369824395607786815225856 + (1363910069840124237877734375 : Int) * 173374792975824311472609034240000) * (173374792975824311472609034240000 : Int) = (-75952336452338192736129405119781 : Int) * 173374792975824311472609034240000 * 4334369824395607786815225856 := rfl
  have hBridge57 : ((q11EdgeS003G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P03AtanValue.lo)) = N3.frac (-75952336452338192736129405119781) (173374792975824311472609034240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1257512266203 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-941510989349 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.hi) - (1 : Rat)) = N3.frac (-941510989349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315366911264981011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (693499171903297245890436136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (554465070387386720079 : Int) * (-941510989349 : Int) * (693499171903297245890436136960000 : Int) = (-522034956979891393512243413438571 : Int) * 315366911264981011250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.hi) - (1 : Rat))) = N3.frac (-522034956979891393512243413438571) (693499171903297245890436136960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (1591871854207 : Int) * (4334369824395607786815225856 : Int) = (1363910069841837830672578125 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082P03AtanValue.hi) = N3.frac (1363910069841837830672578125) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (693499171903297245890436136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (693499171903297245890436136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-522034956979891393512243413438571 : Int) * 4334369824395607786815225856 + (1363910069841837830672578125 : Int) * 693499171903297245890436136960000) * (693499171903297245890436136960000 : Int) = (-303809345805197340604630913438571 : Int) * 693499171903297245890436136960000 * 4334369824395607786815225856 := rfl
  have hBridge77 : ((q11EdgeS003G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P03AtanValue.hi)) = N3.frac (-303809345805197340604630913438571) (693499171903297245890436136960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (173374792975824311472609034240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-481676001758 : Int) * 173374792975824311472609034240000 ≤ (-75952336452338192736129405119781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115249767823907276403966627282944 rfl
  have hInt80 : (-75952336452338192736129405119781 : Int) * 1099511627776 < ((-481676001758 : Int)+1) * 173374792975824311472609034240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58125025151917035068642406957055 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P03AtanValue.lo))) = N3.frac (-481676001758) 1099511627776 := root129_rdn_cert (-481676001758 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (693499171903297245890436136960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-481676001750 : Int)-1) * 693499171903297245890436136960000 < (-303809345805197340604630913438571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175448845091158581965682223611903 rfl
  have hInt84 : (-303809345805197340604630913438571 : Int) * 1099511627776 ≤ (-481676001750 : Int) * 693499171903297245890436136960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518050326812138663924753913348096 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P03AtanValue.hi))) = N3.frac (-481676001750) 1099511627776 := root129_rup_cert (-481676001750 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082P03.g.lo = N3.frac (-240838000879) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-481676001758 : Int) * 549755813888 = (-240838000879 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P03AtanValue.lo))) = q11EdgeS003G004082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082P03.g.hi = N3.frac (-240838000875) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-481676001750 : Int) * 549755813888 = (-240838000875 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P03AtanValue.hi))) = q11EdgeS003G004082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082P03.l.lo = N3.frac (314378066549) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (314378066549 : Int) * 549755813888 = (314378066549 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.lo) = q11EdgeS003G004082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082P03.l.hi = N3.frac (1257512266203) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1257512266203 : Int) * 2199023255552 = (1257512266203 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P03LogValue.hi) = q11EdgeS003G004082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082P03.a.lo = N3.frac (1591871854205) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1591871854205 : Int) * 1099511627776 = (1591871854205 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G004082P03AtanValue.lo = q11EdgeS003G004082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082P03.a.hi = N3.frac (1591871854207) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1591871854207 : Int) * 1099511627776 = (1591871854207 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G004082P03AtanValue.hi = q11EdgeS003G004082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082P03_exact : edge (q11EdgeS003G004082X - pinnedEdge 3) q11EdgeS003G004082Y = q11EdgeS003G004082P03 := by
  rw [q11EdgeS003G004082P03U_exact]
  exact q11EdgeS003G004082P03AtU_exact

end Li2Lean.P0.Q11Data
end
