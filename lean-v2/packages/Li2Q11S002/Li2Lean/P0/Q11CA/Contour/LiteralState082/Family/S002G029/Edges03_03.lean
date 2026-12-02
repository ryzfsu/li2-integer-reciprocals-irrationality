/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G029.Coordinates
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
def q11EdgeS002G029082P03U : Rat := ((8671417326592665759 : Rat) / 4917416293740111250)
def q11EdgeS002G029082P03LogArgument : Rat := ((76079541707559020935685060132391046081 : Rat) / 24180983005940732088312957162376562500)
def q11EdgeS002G029082P03AtanArgument : Rat := ((8671417326592665759 : Rat) / 941309330468750000)
theorem q11EdgeS002G029082P03U_exact : q11EdgeS002G029082X - pinnedEdge 3 = q11EdgeS002G029082P03U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4917416293740111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 32 - (20 : Int) * 19669665174960445000) * (4917416293740111250 : Int) = (8671417326592665759 : Int) * 19669665174960445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G029082X - pinnedEdge 3) = N3.frac (8671417326592665759) (4917416293740111250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082P03U = N3.frac (8671417326592665759) (4917416293740111250) := rfl
  have hInt9 : (4917416293740111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4917416293740111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8671417326592665759 : Int) * 4917416293740111250 = (8671417326592665759 : Int) * 4917416293740111250 := rfl
  have hBridge12 : (q11EdgeS002G029082X - pinnedEdge 3) = q11EdgeS002G029082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082P03LogArgument_exact : q11EdgeS002G029082P03U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082P03LogArgument := by
  have hBridge1 : q11EdgeS002G029082P03U = N3.frac (8671417326592665759) (4917416293740111250) := rfl
  have hInt2 : (4917416293740111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4917416293740111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24180983005940732088312957162376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8671417326592665759 : Int) * (8671417326592665759 : Int) * (24180983005940732088312957162376562500 : Int) = (75193478451931494538590333569891046081 : Int) * 4917416293740111250 * 4917416293740111250 := rfl
  have hBridge6 : (q11EdgeS002G029082P03U * q11EdgeS002G029082P03U) = N3.frac (75193478451931494538590333569891046081) (24180983005940732088312957162376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03U ^ 2) = (q11EdgeS002G029082P03U * q11EdgeS002G029082P03U) := pow_two q11EdgeS002G029082P03U
  have hBridge8 : (q11EdgeS002G029082P03U ^ 2) = N3.frac (75193478451931494538590333569891046081) (24180983005940732088312957162376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt10 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (753047464375000 : Int) * (753047464375000 : Int) * (15475829123802068536520292583921 : Int) = (567080483601616894140625000000 : Int) * 3933933034992089 * 3933933034992089 := rfl
  have hBridge14 : (q11EdgeS002G029082Y * q11EdgeS002G029082Y) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G029082Y ^ 2) = (q11EdgeS002G029082Y * q11EdgeS002G029082Y) := pow_two q11EdgeS002G029082Y
  have hBridge16 : (q11EdgeS002G029082Y ^ 2) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := hBridge15.trans hBridge14
  have hInt17 : (24180983005940732088312957162376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24180983005940732088312957162376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((75193478451931494538590333569891046081 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 24180983005940732088312957162376562500) * (24180983005940732088312957162376562500 : Int) = (76079541707559020935685060132391046081 : Int) * 24180983005940732088312957162376562500 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082P03U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (76079541707559020935685060132391046081) (24180983005940732088312957162376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082P03LogArgument = N3.frac (76079541707559020935685060132391046081) (24180983005940732088312957162376562500) := rfl
  have hInt23 : (24180983005940732088312957162376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24180983005940732088312957162376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76079541707559020935685060132391046081 : Int) * 24180983005940732088312957162376562500 = (76079541707559020935685060132391046081 : Int) * 24180983005940732088312957162376562500 := rfl
  have hBridge26 : ((q11EdgeS002G029082P03U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082P03AtanArgument_exact : q11EdgeS002G029082P03U / q11EdgeS002G029082Y = q11EdgeS002G029082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G029082P03U = N3.frac (8671417326592665759) (4917416293740111250) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (4917416293740111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (941309330468750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8671417326592665759 : Int) * 3933933034992089 * (941309330468750000 : Int) = (8671417326592665759 : Int) * 4917416293740111250 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082P03U / q11EdgeS002G029082Y) = N3.frac (8671417326592665759) (941309330468750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082P03AtanArgument = N3.frac (8671417326592665759) (941309330468750000) := rfl
  have hInt10 : (941309330468750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (941309330468750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8671417326592665759 : Int) * 941309330468750000 = (8671417326592665759 : Int) * 941309330468750000 := rfl
  have hBridge13 : (q11EdgeS002G029082P03U / q11EdgeS002G029082Y) = q11EdgeS002G029082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082P03LogK : Int := 2
def q11EdgeS002G029082P03LogDown : Rat := ((216209005861 : Rat) / 274877906944)
def q11EdgeS002G029082P03LogUp : Rat := ((864836023445 : Rat) / 1099511627776)
def q11EdgeS002G029082P03LogY : Rat := ((-58668901083 : Rat) / 491086912805)
theorem q11EdgeS002G029082P03LogK_exact : logRed q11EdgeS002G029082P03LogArgument = q11EdgeS002G029082P03LogK := by
  have hBridge1 : q11EdgeS002G029082P03LogArgument = N3.frac (76079541707559020935685060132391046081) (24180983005940732088312957162376562500) := rfl
  have hInt2 : (24180983005940732088312957162376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1563554859320024669167804974780393321 : Int) * 76079541707559020935685060132391046081 + (-4919342489197808815286547227617456682 : Int) * 24180983005940732088312957162376562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082P03LogArgument.num = (76079541707559020935685060132391046081 : Int) ∧ q11EdgeS002G029082P03LogArgument.den = (24180983005940732088312957162376562500 : Nat) := N3.canonical hInt2 (1563554859320024669167804974780393321) (-4919342489197808815286547227617456682) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 76079541707559020935685060132391046081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (76079541707559020935685060132391046081 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 76079541707559020935685060132391046081 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 24180983005940732088312957162376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24180983005940732088312957162376562500 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24180983005940732088312957162376562500 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24180983005940732088312957162376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48361966011881464176625914324753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76079541707559020935685060132391046081 : Int) * 1 * (48361966011881464176625914324753125000 : Int) = (76079541707559020935685060132391046081 : Int) * 24180983005940732088312957162376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082P03LogArgument / pow2z (1 : Int)) = N3.frac (76079541707559020935685060132391046081) (48361966011881464176625914324753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (48361966011881464176625914324753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48361966011881464176625914324753124999 rfl
  have hInt41 : (4 : Int) * 48361966011881464176625914324753125000 < (76079541707559020935685060132391046081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34790761075151206100551523098160638242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G029082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (125 : Int) - 124 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G029082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 76079541707559020935685060132391046081 : Int) - (Nat.log2 24180983005940732088312957162376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G029082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G029082P03LogDown_exact : rdn (q11EdgeS002G029082P03LogArgument / pow2z q11EdgeS002G029082P03LogK) = q11EdgeS002G029082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G029082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P03LogArgument = N3.frac (76079541707559020935685060132391046081) (24180983005940732088312957162376562500) := rfl
  have hInt10 : (24180983005940732088312957162376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76079541707559020935685060132391046081 : Int) * 1 * (96723932023762928353251828649506250000 : Int) = (76079541707559020935685060132391046081 : Int) * 24180983005940732088312957162376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P03LogArgument / pow2z q11EdgeS002G029082P03LogK) = N3.frac (76079541707559020935685060132391046081) (96723932023762928353251828649506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (96723932023762928353251828649506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (864836023444 : Int) * 96723932023762928353251828649506250000 ≤ (76079541707559020935685060132391046081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31403402176952276289463055463210545856 rfl
  have hInt18 : (76079541707559020935685060132391046081 : Int) * 1099511627776 < ((864836023444 : Int)+1) * 96723932023762928353251828649506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65320529846810652063788773186295704143 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082P03LogArgument / pow2z q11EdgeS002G029082P03LogK)) = N3.frac (864836023444) 1099511627776 := root129_rdn_cert (864836023444 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P03LogDown = N3.frac (216209005861) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864836023444 : Int) * 274877906944 = (216209005861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082P03LogArgument / pow2z q11EdgeS002G029082P03LogK)) = q11EdgeS002G029082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P03LogUp_exact : rup (q11EdgeS002G029082P03LogArgument / pow2z q11EdgeS002G029082P03LogK) = q11EdgeS002G029082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G029082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P03LogArgument = N3.frac (76079541707559020935685060132391046081) (24180983005940732088312957162376562500) := rfl
  have hInt10 : (24180983005940732088312957162376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76079541707559020935685060132391046081 : Int) * 1 * (96723932023762928353251828649506250000 : Int) = (76079541707559020935685060132391046081 : Int) * 24180983005940732088312957162376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P03LogArgument / pow2z q11EdgeS002G029082P03LogK) = N3.frac (76079541707559020935685060132391046081) (96723932023762928353251828649506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (96723932023762928353251828649506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((864836023445 : Int)-1) * 96723932023762928353251828649506250000 < (76079541707559020935685060132391046081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31403402176952276289463055463210545855 rfl
  have hInt18 : (76079541707559020935685060132391046081 : Int) * 1099511627776 ≤ (864836023445 : Int) * 96723932023762928353251828649506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65320529846810652063788773186295704144 rfl
  have hBridge19 : (rup (q11EdgeS002G029082P03LogArgument / pow2z q11EdgeS002G029082P03LogK)) = N3.frac (864836023445) 1099511627776 := root129_rup_cert (864836023445 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P03LogUp = N3.frac (864836023445) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864836023445 : Int) * 1099511627776 = (864836023445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082P03LogArgument / pow2z q11EdgeS002G029082P03LogK)) = q11EdgeS002G029082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P03LogY_exact : logCoordinate q11EdgeS002G029082P03LogDown = q11EdgeS002G029082P03LogY := by
  have hBridge1 : q11EdgeS002G029082P03LogDown = N3.frac (216209005861) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((216209005861 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-58668901083 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082P03LogDown - (1 : Rat)) = N3.frac (-58668901083) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((216209005861 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (491086912805 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082P03LogDown + (1 : Rat)) = N3.frac (491086912805) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58668901083 : Int) * 274877906944 * (491086912805 : Int) = (-58668901083 : Int) * 274877906944 * (491086912805 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082P03LogDown - (1 : Rat)) / (q11EdgeS002G029082P03LogDown + (1 : Rat))) = N3.frac (-58668901083) (491086912805) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082P03LogDown = ((q11EdgeS002G029082P03LogDown - (1 : Rat)) / (q11EdgeS002G029082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082P03LogDown = N3.frac (-58668901083) (491086912805) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt23 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58668901083 : Int) * 491086912805 = (-58668901083 : Int) * 491086912805 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082P03LogDown = q11EdgeS002G029082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082P03LogH0 : Rat := ((63118021116981145561321458615422094544896114193408610627854900785394275738596628868393568082536977477999226079930977468 : Rat) / 62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125)
def q11EdgeS002G029082P03LogH1 : Rat := ((262723464547850301707741361479405510554554398651467814699710505715806362241285941221271854941261 : Rat) / 781409819639321783920276925480332486747341979390111467163882897060530855092966588385715590234375)
def q11EdgeS002G029082P03LogH2 : Rat := ((218235377664123686255397070947458534497231378417565183785012626938941408 : Rat) / 1080042607423913036088025879142824225614307331967364664712735512356203125)
def q11EdgeS002G029082P03LogH3 : Rat := ((646958259902728152295772515524799784758392975047 : Rat) / 4478413264845328279337553618947802187375774848125)
def q11EdgeS002G029082P03LogH4 : Rat := ((2683808274800383949804276 : Rat) / 23875469236906221623834475)
def q11EdgeS002G029082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P03LogP1 : Rat := ((3442039954286838572889 : Rat) / 241166355928345672968025)
def q11EdgeS002G029082P03LogP2 : Rat := ((11847639046906941772546834781108998165806321 : Rat) / 58161211231757510121266930116205223212672400625)
def q11EdgeS002G029082P03LogP3 : Rat := ((40780046963422533577376564960438770243145447238385637713615431369 : Rat) / 14026527369141727741402933495361353579406588726848891749516045615015625)
def q11EdgeS002G029082P03LogP4 : Rat := ((140366550985794027630571204611546054297338183627532327090349707065050544244452083555041 : Rat) / 3382726491945115947706826517230876566005809434589227130579579640954679026376478737600500390625)
def q11EdgeS002G029082P03LogP5 : Rat := ((483147276738543670685122253112903047041164909722302314534709057381409114057327113234728868510784546121883449 : Rat) / 815799821164679974792381023734896782283556394324629632614436041858016865325052039103045168542646454511752515634765625)
def q11EdgeS002G029082P03LogP6 : Rat := ((1663012230338947401626899961468637212811432449772074988235993212469046335481168771837480483465428620753761755104677993963949214161 : Rat) / 196743470037281958248489689011828897842169215756852928331847621652186699230258935302924582430160951878074341608342592213933104650468994140625)
theorem q11EdgeS002G029082P03LogH6_exact : hsum (q11EdgeS002G029082P03LogY ^ 2) 6 0 = q11EdgeS002G029082P03LogH6 := by
  have hBridge1 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt2 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge6 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge8 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082P03LogH5_exact : hsum (q11EdgeS002G029082P03LogY ^ 2) 5 1 = q11EdgeS002G029082P03LogH5 := by
  have hBridge1 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt2 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge6 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge8 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3442039954286838572889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 241166355928345672968025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH6)) = q11EdgeS002G029082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P03LogY ^ 2) 5 0 q11EdgeS002G029082P03LogH6 q11EdgeS002G029082P03LogH5 q11EdgeS002G029082P03LogH6_exact hBridge32
theorem q11EdgeS002G029082P03LogH4_exact : hsum (q11EdgeS002G029082P03LogY ^ 2) 4 2 = q11EdgeS002G029082P03LogH4 := by
  have hBridge1 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt2 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge6 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge8 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P03LogH4 = N3.frac (2683808274800383949804276) (23875469236906221623834475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2652829915211802402648275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3442039954286838572889 : Int) * (1 : Int) * (2652829915211802402648275 : Int) = (3442039954286838572889 : Int) * 241166355928345672968025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH5) = N3.frac (3442039954286838572889) (2652829915211802402648275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2652829915211802402648275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23875469236906221623834475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2652829915211802402648275 + (3442039954286838572889 : Int) * 9) * (23875469236906221623834475 : Int) = (2683808274800383949804276 : Int) * 9 * 2652829915211802402648275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH5)) = N3.frac (2683808274800383949804276) (23875469236906221623834475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23875469236906221623834475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23875469236906221623834475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2683808274800383949804276 : Int) * 23875469236906221623834475 = (2683808274800383949804276 : Int) * 23875469236906221623834475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH5)) = q11EdgeS002G029082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P03LogY ^ 2) 4 1 q11EdgeS002G029082P03LogH5 q11EdgeS002G029082P03LogH4 q11EdgeS002G029082P03LogH5_exact hBridge32
theorem q11EdgeS002G029082P03LogH3_exact : hsum (q11EdgeS002G029082P03LogY ^ 2) 3 3 = q11EdgeS002G029082P03LogH3 := by
  have hBridge1 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt2 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge6 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge8 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P03LogH3 = N3.frac (646958259902728152295772515524799784758392975047) (4478413264845328279337553618947802187375774848125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P03LogH4 = N3.frac (2683808274800383949804276) (23875469236906221623834475) := rfl
  have hInt19 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23875469236906221623834475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (639773323549332611333936231278257455339396406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3442039954286838572889 : Int) * (2683808274800383949804276 : Int) * (639773323549332611333936231278257455339396406875 : Int) = (1026419479056505851690897749506047059856652596 : Int) * 241166355928345672968025 * 23875469236906221623834475 := rfl
  have hBridge23 : ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH4) = N3.frac (1026419479056505851690897749506047059856652596) (639773323549332611333936231278257455339396406875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (639773323549332611333936231278257455339396406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4478413264845328279337553618947802187375774848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 639773323549332611333936231278257455339396406875 + (1026419479056505851690897749506047059856652596 : Int) * 7) * (4478413264845328279337553618947802187375774848125 : Int) = (646958259902728152295772515524799784758392975047 : Int) * 7 * 639773323549332611333936231278257455339396406875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH4)) = N3.frac (646958259902728152295772515524799784758392975047) (4478413264845328279337553618947802187375774848125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4478413264845328279337553618947802187375774848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4478413264845328279337553618947802187375774848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (646958259902728152295772515524799784758392975047 : Int) * 4478413264845328279337553618947802187375774848125 = (646958259902728152295772515524799784758392975047 : Int) * 4478413264845328279337553618947802187375774848125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH4)) = q11EdgeS002G029082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P03LogY ^ 2) 3 2 q11EdgeS002G029082P03LogH4 q11EdgeS002G029082P03LogH3 q11EdgeS002G029082P03LogH4_exact hBridge32
theorem q11EdgeS002G029082P03LogH2_exact : hsum (q11EdgeS002G029082P03LogY ^ 2) 2 4 = q11EdgeS002G029082P03LogH2 := by
  have hBridge1 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt2 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge6 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge8 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P03LogH2 = N3.frac (218235377664123686255397070947458534497231378417565183785012626938941408) (1080042607423913036088025879142824225614307331967364664712735512356203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P03LogH3 = N3.frac (646958259902728152295772515524799784758392975047) (4478413264845328279337553618947802187375774848125) := rfl
  have hInt19 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4478413264845328279337553618947802187375774848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1080042607423913036088025879142824225614307331967364664712735512356203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3442039954286838572889 : Int) * (646958259902728152295772515524799784758392975047 : Int) * (1080042607423913036088025879142824225614307331967364664712735512356203125 : Int) = (2226856179341079037791895118893689374369912024092250842465524467700783 : Int) * 241166355928345672968025 * 4478413264845328279337553618947802187375774848125 := rfl
  have hBridge23 : ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH3) = N3.frac (2226856179341079037791895118893689374369912024092250842465524467700783) (1080042607423913036088025879142824225614307331967364664712735512356203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1080042607423913036088025879142824225614307331967364664712735512356203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1080042607423913036088025879142824225614307331967364664712735512356203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1080042607423913036088025879142824225614307331967364664712735512356203125 + (2226856179341079037791895118893689374369912024092250842465524467700783 : Int) * 5) * (1080042607423913036088025879142824225614307331967364664712735512356203125 : Int) = (218235377664123686255397070947458534497231378417565183785012626938941408 : Int) * 5 * 1080042607423913036088025879142824225614307331967364664712735512356203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH3)) = N3.frac (218235377664123686255397070947458534497231378417565183785012626938941408) (1080042607423913036088025879142824225614307331967364664712735512356203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1080042607423913036088025879142824225614307331967364664712735512356203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1080042607423913036088025879142824225614307331967364664712735512356203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (218235377664123686255397070947458534497231378417565183785012626938941408 : Int) * 1080042607423913036088025879142824225614307331967364664712735512356203125 = (218235377664123686255397070947458534497231378417565183785012626938941408 : Int) * 1080042607423913036088025879142824225614307331967364664712735512356203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH3)) = q11EdgeS002G029082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P03LogY ^ 2) 2 3 q11EdgeS002G029082P03LogH3 q11EdgeS002G029082P03LogH2 q11EdgeS002G029082P03LogH3_exact hBridge32
theorem q11EdgeS002G029082P03LogH1_exact : hsum (q11EdgeS002G029082P03LogY ^ 2) 1 5 = q11EdgeS002G029082P03LogH1 := by
  have hBridge1 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt2 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge6 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge8 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P03LogH1 = N3.frac (262723464547850301707741361479405510554554398651467814699710505715806362241285941221271854941261) (781409819639321783920276925480332486747341979390111467163882897060530855092966588385715590234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P03LogH2 = N3.frac (218235377664123686255397070947458534497231378417565183785012626938941408) (1080042607423913036088025879142824225614307331967364664712735512356203125) := rfl
  have hInt19 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1080042607423913036088025879142824225614307331967364664712735512356203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260469939879773927973425641826777495582447326463370489054627632353510285030988862795238530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3442039954286838572889 : Int) * (218235377664123686255397070947458534497231378417565183785012626938941408 : Int) * (260469939879773927973425641826777495582447326463370489054627632353510285030988862795238530078125 : Int) = (751174889358791244771906550876004990702357396032441881694291120765359070099026142011108287712 : Int) * 241166355928345672968025 * 1080042607423913036088025879142824225614307331967364664712735512356203125 := rfl
  have hBridge23 : ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH2) = N3.frac (751174889358791244771906550876004990702357396032441881694291120765359070099026142011108287712) (260469939879773927973425641826777495582447326463370489054627632353510285030988862795238530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (260469939879773927973425641826777495582447326463370489054627632353510285030988862795238530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (781409819639321783920276925480332486747341979390111467163882897060530855092966588385715590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 260469939879773927973425641826777495582447326463370489054627632353510285030988862795238530078125 + (751174889358791244771906550876004990702357396032441881694291120765359070099026142011108287712 : Int) * 3) * (781409819639321783920276925480332486747341979390111467163882897060530855092966588385715590234375 : Int) = (262723464547850301707741361479405510554554398651467814699710505715806362241285941221271854941261 : Int) * 3 * 260469939879773927973425641826777495582447326463370489054627632353510285030988862795238530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH2)) = N3.frac (262723464547850301707741361479405510554554398651467814699710505715806362241285941221271854941261) (781409819639321783920276925480332486747341979390111467163882897060530855092966588385715590234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (781409819639321783920276925480332486747341979390111467163882897060530855092966588385715590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (781409819639321783920276925480332486747341979390111467163882897060530855092966588385715590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (262723464547850301707741361479405510554554398651467814699710505715806362241285941221271854941261 : Int) * 781409819639321783920276925480332486747341979390111467163882897060530855092966588385715590234375 = (262723464547850301707741361479405510554554398651467814699710505715806362241285941221271854941261 : Int) * 781409819639321783920276925480332486747341979390111467163882897060530855092966588385715590234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH2)) = q11EdgeS002G029082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P03LogY ^ 2) 1 4 q11EdgeS002G029082P03LogH2 q11EdgeS002G029082P03LogH1 q11EdgeS002G029082P03LogH2_exact hBridge32
theorem q11EdgeS002G029082P03LogH0_exact : hsum (q11EdgeS002G029082P03LogY ^ 2) 0 6 = q11EdgeS002G029082P03LogH0 := by
  have hBridge1 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt2 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge6 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge8 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P03LogH0 = N3.frac (63118021116981145561321458615422094544896114193408610627854900785394275738596628868393568082536977477999226079930977468) (62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P03LogH1 = N3.frac (262723464547850301707741361479405510554554398651467814699710505715806362241285941221271854941261) (781409819639321783920276925480332486747341979390111467163882897060530855092966588385715590234375) := rfl
  have hInt19 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (781409819639321783920276925480332486747341979390111467163882897060530855092966588385715590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3442039954286838572889 : Int) * (262723464547850301707741361479405510554554398651467814699710505715806362241285941221271854941261 : Int) * (62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125 : Int) = (301434887300787502308119787835042309062271830412128916543325562326977108567621857459090104753200480594282376054024343 : Int) * 241166355928345672968025 * 781409819639321783920276925480332486747341979390111467163882897060530855092966588385715590234375 := rfl
  have hBridge23 : ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH1) = N3.frac (301434887300787502308119787835042309062271830412128916543325562326977108567621857459090104753200480594282376054024343) (62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125 + (301434887300787502308119787835042309062271830412128916543325562326977108567621857459090104753200480594282376054024343 : Int) * 1) * (62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125 : Int) = (63118021116981145561321458615422094544896114193408610627854900785394275738596628868393568082536977477999226079930977468 : Int) * 1 * 62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH1)) = N3.frac (63118021116981145561321458615422094544896114193408610627854900785394275738596628868393568082536977477999226079930977468) (62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63118021116981145561321458615422094544896114193408610627854900785394275738596628868393568082536977477999226079930977468 : Int) * 62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125 = (63118021116981145561321458615422094544896114193408610627854900785394275738596628868393568082536977477999226079930977468 : Int) * 62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P03LogY ^ 2) * q11EdgeS002G029082P03LogH1)) = q11EdgeS002G029082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P03LogY ^ 2) 0 5 q11EdgeS002G029082P03LogH1 q11EdgeS002G029082P03LogH0 q11EdgeS002G029082P03LogH1_exact hBridge32
theorem q11EdgeS002G029082P03LogP0_exact : (q11EdgeS002G029082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P03LogP0 := by
  have hBridge1 : q11EdgeS002G029082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082P03LogP1_exact : (q11EdgeS002G029082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P03LogP1 := by
  have hBridge1 : q11EdgeS002G029082P03LogP1 = N3.frac (3442039954286838572889) (241166355928345672968025) := rfl
  have hBridge2 : q11EdgeS002G029082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt4 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge8 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge10 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3442039954286838572889 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 1 * 241166355928345672968025 := rfl
  have hBridge15 : (q11EdgeS002G029082P03LogP0 * (q11EdgeS002G029082P03LogY ^ 2)) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3442039954286838572889 : Int) * 241166355928345672968025 = (3442039954286838572889 : Int) * 241166355928345672968025 := rfl
  have hBridge19 : (q11EdgeS002G029082P03LogP0 * (q11EdgeS002G029082P03LogY ^ 2)) = q11EdgeS002G029082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P03LogY ^ 2) 0 q11EdgeS002G029082P03LogP0 q11EdgeS002G029082P03LogP1 q11EdgeS002G029082P03LogP0_exact hBridge19
theorem q11EdgeS002G029082P03LogP2_exact : (q11EdgeS002G029082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P03LogP2 := by
  have hBridge1 : q11EdgeS002G029082P03LogP2 = N3.frac (11847639046906941772546834781108998165806321) (58161211231757510121266930116205223212672400625) := rfl
  have hBridge2 : q11EdgeS002G029082P03LogP1 = N3.frac (3442039954286838572889) (241166355928345672968025) := rfl
  have hBridge3 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt4 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge8 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge10 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge9.trans hBridge8
  have hInt11 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58161211231757510121266930116205223212672400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3442039954286838572889 : Int) * (3442039954286838572889 : Int) * (58161211231757510121266930116205223212672400625 : Int) = (11847639046906941772546834781108998165806321 : Int) * 241166355928345672968025 * 241166355928345672968025 := rfl
  have hBridge15 : (q11EdgeS002G029082P03LogP1 * (q11EdgeS002G029082P03LogY ^ 2)) = N3.frac (11847639046906941772546834781108998165806321) (58161211231757510121266930116205223212672400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58161211231757510121266930116205223212672400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58161211231757510121266930116205223212672400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11847639046906941772546834781108998165806321 : Int) * 58161211231757510121266930116205223212672400625 = (11847639046906941772546834781108998165806321 : Int) * 58161211231757510121266930116205223212672400625 := rfl
  have hBridge19 : (q11EdgeS002G029082P03LogP1 * (q11EdgeS002G029082P03LogY ^ 2)) = q11EdgeS002G029082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P03LogY ^ 2) 1 q11EdgeS002G029082P03LogP1 q11EdgeS002G029082P03LogP2 q11EdgeS002G029082P03LogP1_exact hBridge19
theorem q11EdgeS002G029082P03LogP3_exact : (q11EdgeS002G029082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P03LogP3 := by
  have hBridge1 : q11EdgeS002G029082P03LogP3 = N3.frac (40780046963422533577376564960438770243145447238385637713615431369) (14026527369141727741402933495361353579406588726848891749516045615015625) := rfl
  have hBridge2 : q11EdgeS002G029082P03LogP2 = N3.frac (11847639046906941772546834781108998165806321) (58161211231757510121266930116205223212672400625) := rfl
  have hBridge3 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt4 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge8 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge10 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge9.trans hBridge8
  have hInt11 : (58161211231757510121266930116205223212672400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14026527369141727741402933495361353579406588726848891749516045615015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11847639046906941772546834781108998165806321 : Int) * (3442039954286838572889 : Int) * (14026527369141727741402933495361353579406588726848891749516045615015625 : Int) = (40780046963422533577376564960438770243145447238385637713615431369 : Int) * 58161211231757510121266930116205223212672400625 * 241166355928345672968025 := rfl
  have hBridge15 : (q11EdgeS002G029082P03LogP2 * (q11EdgeS002G029082P03LogY ^ 2)) = N3.frac (40780046963422533577376564960438770243145447238385637713615431369) (14026527369141727741402933495361353579406588726848891749516045615015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14026527369141727741402933495361353579406588726848891749516045615015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14026527369141727741402933495361353579406588726848891749516045615015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40780046963422533577376564960438770243145447238385637713615431369 : Int) * 14026527369141727741402933495361353579406588726848891749516045615015625 = (40780046963422533577376564960438770243145447238385637713615431369 : Int) * 14026527369141727741402933495361353579406588726848891749516045615015625 := rfl
  have hBridge19 : (q11EdgeS002G029082P03LogP2 * (q11EdgeS002G029082P03LogY ^ 2)) = q11EdgeS002G029082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P03LogY ^ 2) 2 q11EdgeS002G029082P03LogP2 q11EdgeS002G029082P03LogP3 q11EdgeS002G029082P03LogP2_exact hBridge19
theorem q11EdgeS002G029082P03LogP4_exact : (q11EdgeS002G029082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P03LogP4 := by
  have hBridge1 : q11EdgeS002G029082P03LogP4 = N3.frac (140366550985794027630571204611546054297338183627532327090349707065050544244452083555041) (3382726491945115947706826517230876566005809434589227130579579640954679026376478737600500390625) := rfl
  have hBridge2 : q11EdgeS002G029082P03LogP3 = N3.frac (40780046963422533577376564960438770243145447238385637713615431369) (14026527369141727741402933495361353579406588726848891749516045615015625) := rfl
  have hBridge3 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt4 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge8 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge10 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge9.trans hBridge8
  have hInt11 : (14026527369141727741402933495361353579406588726848891749516045615015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3382726491945115947706826517230876566005809434589227130579579640954679026376478737600500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40780046963422533577376564960438770243145447238385637713615431369 : Int) * (3442039954286838572889 : Int) * (3382726491945115947706826517230876566005809434589227130579579640954679026376478737600500390625 : Int) = (140366550985794027630571204611546054297338183627532327090349707065050544244452083555041 : Int) * 14026527369141727741402933495361353579406588726848891749516045615015625 * 241166355928345672968025 := rfl
  have hBridge15 : (q11EdgeS002G029082P03LogP3 * (q11EdgeS002G029082P03LogY ^ 2)) = N3.frac (140366550985794027630571204611546054297338183627532327090349707065050544244452083555041) (3382726491945115947706826517230876566005809434589227130579579640954679026376478737600500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3382726491945115947706826517230876566005809434589227130579579640954679026376478737600500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3382726491945115947706826517230876566005809434589227130579579640954679026376478737600500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140366550985794027630571204611546054297338183627532327090349707065050544244452083555041 : Int) * 3382726491945115947706826517230876566005809434589227130579579640954679026376478737600500390625 = (140366550985794027630571204611546054297338183627532327090349707065050544244452083555041 : Int) * 3382726491945115947706826517230876566005809434589227130579579640954679026376478737600500390625 := rfl
  have hBridge19 : (q11EdgeS002G029082P03LogP3 * (q11EdgeS002G029082P03LogY ^ 2)) = q11EdgeS002G029082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P03LogY ^ 2) 3 q11EdgeS002G029082P03LogP3 q11EdgeS002G029082P03LogP4 q11EdgeS002G029082P03LogP3_exact hBridge19
theorem q11EdgeS002G029082P03LogP5_exact : (q11EdgeS002G029082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P03LogP5 := by
  have hBridge1 : q11EdgeS002G029082P03LogP5 = N3.frac (483147276738543670685122253112903047041164909722302314534709057381409114057327113234728868510784546121883449) (815799821164679974792381023734896782283556394324629632614436041858016865325052039103045168542646454511752515634765625) := rfl
  have hBridge2 : q11EdgeS002G029082P03LogP4 = N3.frac (140366550985794027630571204611546054297338183627532327090349707065050544244452083555041) (3382726491945115947706826517230876566005809434589227130579579640954679026376478737600500390625) := rfl
  have hBridge3 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt4 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge8 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge10 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge9.trans hBridge8
  have hInt11 : (3382726491945115947706826517230876566005809434589227130579579640954679026376478737600500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (815799821164679974792381023734896782283556394324629632614436041858016865325052039103045168542646454511752515634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140366550985794027630571204611546054297338183627532327090349707065050544244452083555041 : Int) * (3442039954286838572889 : Int) * (815799821164679974792381023734896782283556394324629632614436041858016865325052039103045168542646454511752515634765625 : Int) = (483147276738543670685122253112903047041164909722302314534709057381409114057327113234728868510784546121883449 : Int) * 3382726491945115947706826517230876566005809434589227130579579640954679026376478737600500390625 * 241166355928345672968025 := rfl
  have hBridge15 : (q11EdgeS002G029082P03LogP4 * (q11EdgeS002G029082P03LogY ^ 2)) = N3.frac (483147276738543670685122253112903047041164909722302314534709057381409114057327113234728868510784546121883449) (815799821164679974792381023734896782283556394324629632614436041858016865325052039103045168542646454511752515634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (815799821164679974792381023734896782283556394324629632614436041858016865325052039103045168542646454511752515634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (815799821164679974792381023734896782283556394324629632614436041858016865325052039103045168542646454511752515634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (483147276738543670685122253112903047041164909722302314534709057381409114057327113234728868510784546121883449 : Int) * 815799821164679974792381023734896782283556394324629632614436041858016865325052039103045168542646454511752515634765625 = (483147276738543670685122253112903047041164909722302314534709057381409114057327113234728868510784546121883449 : Int) * 815799821164679974792381023734896782283556394324629632614436041858016865325052039103045168542646454511752515634765625 := rfl
  have hBridge19 : (q11EdgeS002G029082P03LogP4 * (q11EdgeS002G029082P03LogY ^ 2)) = q11EdgeS002G029082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P03LogY ^ 2) 4 q11EdgeS002G029082P03LogP4 q11EdgeS002G029082P03LogP5 q11EdgeS002G029082P03LogP4_exact hBridge19
theorem q11EdgeS002G029082P03LogP6_exact : (q11EdgeS002G029082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P03LogP6 := by
  have hBridge1 : q11EdgeS002G029082P03LogP6 = N3.frac (1663012230338947401626899961468637212811432449772074988235993212469046335481168771837480483465428620753761755104677993963949214161) (196743470037281958248489689011828897842169215756852928331847621652186699230258935302924582430160951878074341608342592213933104650468994140625) := rfl
  have hBridge2 : q11EdgeS002G029082P03LogP5 = N3.frac (483147276738543670685122253112903047041164909722302314534709057381409114057327113234728868510784546121883449) (815799821164679974792381023734896782283556394324629632614436041858016865325052039103045168542646454511752515634765625) := rfl
  have hBridge3 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hInt4 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge8 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge10 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge9.trans hBridge8
  have hInt11 : (815799821164679974792381023734896782283556394324629632614436041858016865325052039103045168542646454511752515634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (196743470037281958248489689011828897842169215756852928331847621652186699230258935302924582430160951878074341608342592213933104650468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (483147276738543670685122253112903047041164909722302314534709057381409114057327113234728868510784546121883449 : Int) * (3442039954286838572889 : Int) * (196743470037281958248489689011828897842169215756852928331847621652186699230258935302924582430160951878074341608342592213933104650468994140625 : Int) = (1663012230338947401626899961468637212811432449772074988235993212469046335481168771837480483465428620753761755104677993963949214161 : Int) * 815799821164679974792381023734896782283556394324629632614436041858016865325052039103045168542646454511752515634765625 * 241166355928345672968025 := rfl
  have hBridge15 : (q11EdgeS002G029082P03LogP5 * (q11EdgeS002G029082P03LogY ^ 2)) = N3.frac (1663012230338947401626899961468637212811432449772074988235993212469046335481168771837480483465428620753761755104677993963949214161) (196743470037281958248489689011828897842169215756852928331847621652186699230258935302924582430160951878074341608342592213933104650468994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (196743470037281958248489689011828897842169215756852928331847621652186699230258935302924582430160951878074341608342592213933104650468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (196743470037281958248489689011828897842169215756852928331847621652186699230258935302924582430160951878074341608342592213933104650468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1663012230338947401626899961468637212811432449772074988235993212469046335481168771837480483465428620753761755104677993963949214161 : Int) * 196743470037281958248489689011828897842169215756852928331847621652186699230258935302924582430160951878074341608342592213933104650468994140625 = (1663012230338947401626899961468637212811432449772074988235993212469046335481168771837480483465428620753761755104677993963949214161 : Int) * 196743470037281958248489689011828897842169215756852928331847621652186699230258935302924582430160951878074341608342592213933104650468994140625 := rfl
  have hBridge19 : (q11EdgeS002G029082P03LogP5 * (q11EdgeS002G029082P03LogY ^ 2)) = q11EdgeS002G029082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P03LogY ^ 2) 5 q11EdgeS002G029082P03LogP5 q11EdgeS002G029082P03LogP6 q11EdgeS002G029082P03LogP5_exact hBridge19
def q11EdgeS002G029082P03LogPositive : QI := ⟨((1260274407449 : Rat) / 1099511627776), ((39383575233 : Rat) / 34359738368)⟩
theorem q11EdgeS002G029082P03LogPositive_exact : logPos q11EdgeS002G029082P03LogArgument q11EdgeS002G029082P03LogK = q11EdgeS002G029082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082P03LogArgument q11EdgeS002G029082P03LogK q11EdgeS002G029082P03LogDown q11EdgeS002G029082P03LogUp q11EdgeS002G029082P03LogY q11EdgeS002G029082P03LogH0 q11EdgeS002G029082P03LogP6 q11EdgeS002G029082P03LogPositive
    q11EdgeS002G029082P03LogDown_exact q11EdgeS002G029082P03LogUp_exact q11EdgeS002G029082P03LogY_exact q11EdgeS002G029082P03LogH0_exact q11EdgeS002G029082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P03LogDown = N3.frac (216209005861) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G029082P03LogUp = N3.frac (864836023445) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082P03LogY = N3.frac (-58668901083) (491086912805) := rfl
  have hBridge7 : q11EdgeS002G029082P03LogH0 = N3.frac (63118021116981145561321458615422094544896114193408610627854900785394275738596628868393568082536977477999226079930977468) (62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125) := rfl
  have hBridge8 : q11EdgeS002G029082P03LogP6 = N3.frac (1663012230338947401626899961468637212811432449772074988235993212469046335481168771837480483465428620753761755104677993963949214161) (196743470037281958248489689011828897842169215756852928331847621652186699230258935302924582430160951878074341608342592213933104650468994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (216209005861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216209005860 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (491086912805 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491086912804 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58668901083 : Int) * 1 < (0 : Int) * 491086912805 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58668901082 rfl
  have hBridge16 : q11EdgeS002G029082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G029082P03LogY) = N3.frac (58668901083) (491086912805) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58668901083) (491086912805))
  have hInt18 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58668901083 : Int) * (63118021116981145561321458615422094544896114193408610627854900785394275738596628868393568082536977477999226079930977468 : Int) * (30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625 : Int) = (-3703064937466872000513193166273477003147184026124162107526081698655075774462152384317044470947787911346535403634024368537593797844 : Int) * 491086912805 * 62816586229680358059013338827587052235833842362996481711311575223067298630029007010934477977783776997404943703876953125 := rfl
  have hBridge22 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogH0) = N3.frac (-3703064937466872000513193166273477003147184026124162107526081698655075774462152384317044470947787911346535403634024368537593797844) (30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3703064937466872000513193166273477003147184026124162107526081698655075774462152384317044470947787911346535403634024368537593797844 : Int) * (30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625 : Int) = (-7406129874933744001026386332546954006294368052248324215052163397310151548924304768634088941895575822693070807268048737075187595688 : Int) * 1 * 30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogH0)) = N3.frac (-7406129874933744001026386332546954006294368052248324215052163397310151548924304768634088941895575822693070807268048737075187595688) (30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (196743470037281958248489689011828897842169215756852928331847621652186699230258935302924582430160951878074341608342592213933104650468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96618143315151815129575706430693584568196606310440866096910967078854039602470930378679460673371486377063695188723922043131438469587806927893165283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58668901083 : Int) * (1663012230338947401626899961468637212811432449772074988235993212469046335481168771837480483465428620753761755104677993963949214161 : Int) * (96618143315151815129575706430693584568196606310440866096910967078854039602470930378679460673371486377063695188723922043131438469587806927893165283203125 : Int) = (97567100041574916668388467111339988045246750727214233380475874442605881655688323884161738636376248801199569310384823538437807513647291836363 : Int) * 491086912805 * 196743470037281958248489689011828897842169215756852928331847621652186699230258935302924582430160951878074341608342592213933104650468994140625 := rfl
  have hBridge32 : ((-q11EdgeS002G029082P03LogY) * q11EdgeS002G029082P03LogP6) = N3.frac (97567100041574916668388467111339988045246750727214233380475874442605881655688323884161738636376248801199569310384823538437807513647291836363) (96618143315151815129575706430693584568196606310440866096910967078854039602470930378679460673371486377063695188723922043131438469587806927893165283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (491086912805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58668901083 : Int) * (-58668901083 : Int) * (241166355928345672968025 : Int) = (3442039954286838572889 : Int) * 491086912805 * 491086912805 := rfl
  have hBridge37 : (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) = N3.frac (3442039954286838572889) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G029082P03LogY ^ 2) = (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogY) := pow_two q11EdgeS002G029082P03LogY
  have hBridge39 : (q11EdgeS002G029082P03LogY ^ 2) = N3.frac (3442039954286838572889) (241166355928345672968025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 241166355928345672968025 - (3442039954286838572889 : Int) * 1) * (241166355928345672968025 : Int) = (237724315974058834395136 : Int) * 1 * 241166355928345672968025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G029082P03LogY ^ 2)) = N3.frac (237724315974058834395136) (241166355928345672968025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (96618143315151815129575706430693584568196606310440866096910967078854039602470930378679460673371486377063695188723922043131438469587806927893165283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (241166355928345672968025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (95239163613279244503995756736020405403510567956422238039792502222737276164378612042679404143456133282568259744749770807356943670958458352435200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (237724315974058834395136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (97567100041574916668388467111339988045246750727214233380475874442605881655688323884161738636376248801199569310384823538437807513647291836363 : Int) * 241166355928345672968025 * (95239163613279244503995756736020405403510567956422238039792502222737276164378612042679404143456133282568259744749770807356943670958458352435200000000000 : Int) = (97567100041574916668388467111339988045246750727214233380475874442605881655688323884161738636376248801199569310384823538437807513647291836363 : Int) * 96618143315151815129575706430693584568196606310440866096910967078854039602470930378679460673371486377063695188723922043131438469587806927893165283203125 * (237724315974058834395136 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G029082P03LogY) * q11EdgeS002G029082P03LogP6) / ((1 : Rat) - (q11EdgeS002G029082P03LogY ^ 2))) = N3.frac (97567100041574916668388467111339988045246750727214233380475874442605881655688323884161738636376248801199569310384823538437807513647291836363) (95239163613279244503995756736020405403510567956422238039792502222737276164378612042679404143456133282568259744749770807356943670958458352435200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95239163613279244503995756736020405403510567956422238039792502222737276164378612042679404143456133282568259744749770807356943670958458352435200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (47619581806639622251997878368010202701755283978211119019896251111368638082189306021339702071728066641284129872374885403678471835479229176217600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (97567100041574916668388467111339988045246750727214233380475874442605881655688323884161738636376248801199569310384823538437807513647291836363 : Int) * (47619581806639622251997878368010202701755283978211119019896251111368638082189306021339702071728066641284129872374885403678471835479229176217600000000000 : Int) = (97567100041574916668388467111339988045246750727214233380475874442605881655688323884161738636376248801199569310384823538437807513647291836363 : Int) * 1 * 95239163613279244503995756736020405403510567956422238039792502222737276164378612042679404143456133282568259744749770807356943670958458352435200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G029082P03LogY) * q11EdgeS002G029082P03LogP6) / ((1 : Rat) - (q11EdgeS002G029082P03LogY ^ 2)))) = N3.frac (97567100041574916668388467111339988045246750727214233380475874442605881655688323884161738636376248801199569310384823538437807513647291836363) (47619581806639622251997878368010202701755283978211119019896251111368638082189306021339702071728066641284129872374885403678471835479229176217600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G029082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G029082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G029082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G029082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((864836023445 : Int) * 274877906944 - (216209005861 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G029082P03LogUp - q11EdgeS002G029082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (864836023444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (216209005861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (864836023444 : Int) = (1 : Int) * 1099511627776 * (216209005861 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G029082P03LogUp - q11EdgeS002G029082P03LogDown) / q11EdgeS002G029082P03LogDown) = N3.frac (1) (864836023444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (47619581806639622251997878368010202701755283978211119019896251111368638082189306021339702071728066641284129872374885403678471835479229176217600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (733341559822250182680767326867357121607031373264451232906402267115077026465715312728631411904612226275775600034573235216648466266380129313751040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7406129874933744001026386332546954006294368052248324215052163397310151548924304768634088941895575822693070807268048737075187595688 : Int) * 47619581806639622251997878368010202701755283978211119019896251111368638082189306021339702071728066641284129872374885403678471835479229176217600000000000 - (97567100041574916668388467111339988045246750727214233380475874442605881655688323884161738636376248801199569310384823538437807513647291836363 : Int) * 30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625) * (733341559822250182680767326867357121607031373264451232906402267115077026465715312728631411904612226275775600034573235216648466266380129313751040000000000 : Int) = (-176061715854869152979271656815309521432176515125757910750416440289509126917863723401779458087147600818437135897553217976421684229764368163715971654457347 : Int) * 30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625 * 47619581806639622251997878368010202701755283978211119019896251111368638082189306021339702071728066641284129872374885403678471835479229176217600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P03LogY) * q11EdgeS002G029082P03LogP6) / ((1 : Rat) - (q11EdgeS002G029082P03LogY ^ 2))))) = N3.frac (-176061715854869152979271656815309521432176515125757910750416440289509126917863723401779458087147600818437135897553217976421684229764368163715971654457347) (733341559822250182680767326867357121607031373264451232906402267115077026465715312728631411904612226275775600034573235216648466266380129313751040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G029082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (733341559822250182680767326867357121607031373264451232906402267115077026465715312728631411904612226275775600034573235216648466266380129313751040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (35807693350695809701209342132195171953468328772678282856757923198978370432896255504327705659404893861121855470438146250812913391913092251648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-176061715854869152979271656815309521432176515125757910750416440289509126917863723401779458087147600818437135897553217976421684229764368163715971654457347 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 733341559822250182680767326867357121607031373264451232906402267115077026465715312728631411904612226275775600034573235216648466266380129313751040000000000) * (35807693350695809701209342132195171953468328772678282856757923198978370432896255504327705659404893861121855470438146250812913391913092251648000000000000000000000 : Int) = (41043239907303770069632634620015536870748912867401414994802468967592808845565055032218017393124514425901451353455675531123405998038796663403378029684309029854057 : Int) * 733341559822250182680767326867357121607031373264451232906402267115077026465715312728631411904612226275775600034573235216648466266380129313751040000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P03LogY) * q11EdgeS002G029082P03LogP6) / ((1 : Rat) - (q11EdgeS002G029082P03LogY ^ 2))))) + ((q11EdgeS002G029082P03LogK : Rat) * L2.lo)) = N3.frac (41043239907303770069632634620015536870748912867401414994802468967592808845565055032218017393124514425901451353455675531123405998038796663403378029684309029854057) (35807693350695809701209342132195171953468328772678282856757923198978370432896255504327705659404893861121855470438146250812913391913092251648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (47619581806639622251997878368010202701755283978211119019896251111368638082189306021339702071728066641284129872374885403678471835479229176217600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3666707799111250913403836634336785608035156866322256164532011335575385132328576563643157059523061131378878000172866176083242331331900646568755200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7406129874933744001026386332546954006294368052248324215052163397310151548924304768634088941895575822693070807268048737075187595688 : Int) * 47619581806639622251997878368010202701755283978211119019896251111368638082189306021339702071728066641284129872374885403678471835479229176217600000000000 + (97567100041574916668388467111339988045246750727214233380475874442605881655688323884161738636376248801199569310384823538437807513647291836363 : Int) * 30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625) * (3666707799111250913403836634336785608035156866322256164532011335575385132328576563643157059523061131378878000172866176083242331331900646568755200000000000 : Int) = (-880308579259320431489955746909615783225736217469821554140091209506952349925157311233921288557577096342183737172381356208309158323902418461478175329486833 : Int) * 30848403404482801701147862569155163649885914440984968372684644723757648906971950920599513668244094421468166299981755019745947265625 * 47619581806639622251997878368010202701755283978211119019896251111368638082189306021339702071728066641284129872374885403678471835479229176217600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P03LogY) * q11EdgeS002G029082P03LogP6) / ((1 : Rat) - (q11EdgeS002G029082P03LogY ^ 2))))) = N3.frac (-880308579259320431489955746909615783225736217469821554140091209506952349925157311233921288557577096342183737172381356208309158323902418461478175329486833) (3666707799111250913403836634336785608035156866322256164532011335575385132328576563643157059523061131378878000172866176083242331331900646568755200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3666707799111250913403836634336785608035156866322256164532011335575385132328576563643157059523061131378878000172866176083242331331900646568755200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (864836023444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3666707799111250913403836634336785608035156866322256164532011335575385132328576563643157059523061131378878000172866176083242331331900646568755200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-880308579259320431489955746909615783225736217469821554140091209506952349925157311233921288557577096342183737172381356208309158323902418461478175329486833 : Int) * 864836023444 + (1 : Int) * 3666707799111250913403836634336785608035156866322256164532011335575385132328576563643157059523061131378878000172866176083242331331900646568755200000000000) * (3666707799111250913403836634336785608035156866322256164532011335575385132328576563643157059523061131378878000172866176083242331331900646568755200000000000 : Int) = (-880308579255080659209761548730387519693101850550596338247128503548927553483239933432791858938591752216788109035250418142276807501294652773977375329486833 : Int) * 3666707799111250913403836634336785608035156866322256164532011335575385132328576563643157059523061131378878000172866176083242331331900646568755200000000000 * 864836023444 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P03LogY) * q11EdgeS002G029082P03LogP6) / ((1 : Rat) - (q11EdgeS002G029082P03LogY ^ 2))))) + ((q11EdgeS002G029082P03LogUp - q11EdgeS002G029082P03LogDown) / q11EdgeS002G029082P03LogDown)) = N3.frac (-880308579255080659209761548730387519693101850550596338247128503548927553483239933432791858938591752216788109035250418142276807501294652773977375329486833) (3666707799111250913403836634336785608035156866322256164532011335575385132328576563643157059523061131378878000172866176083242331331900646568755200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G029082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3666707799111250913403836634336785608035156866322256164532011335575385132328576563643157059523061131378878000172866176083242331331900646568755200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (35807693350695809701209342132195171953468328772678282856757923198978370432896255504327705659404893861121855470438146250812913391913092251648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-880308579255080659209761548730387519693101850550596338247128503548927553483239933432791858938591752216788109035250418142276807501294652773977375329486833 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3666707799111250913403836634336785608035156866322256164532011335575385132328576563643157059523061131378878000172866176083242331331900646568755200000000000) * (35807693350695809701209342132195171953468328772678282856757923198978370432896255504327705659404893861121855470438146250812913391913092251648000000000000000000000 : Int) = (41043239907491905867424921250331773094328877695007535958874969081179357609580120522913878738454625802880786163724833675679942811006305651653074978956415507326103 : Int) * 3666707799111250913403836634336785608035156866322256164532011335575385132328576563643157059523061131378878000172866176083242331331900646568755200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P03LogY) * q11EdgeS002G029082P03LogP6) / ((1 : Rat) - (q11EdgeS002G029082P03LogY ^ 2))))) + ((q11EdgeS002G029082P03LogUp - q11EdgeS002G029082P03LogDown) / q11EdgeS002G029082P03LogDown)) + ((q11EdgeS002G029082P03LogK : Rat) * L2.hi)) = N3.frac (41043239907491905867424921250331773094328877695007535958874969081179357609580120522913878738454625802880786163724833675679942811006305651653074978956415507326103) (35807693350695809701209342132195171953468328772678282856757923198978370432896255504327705659404893861121855470438146250812913391913092251648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (35807693350695809701209342132195171953468328772678282856757923198978370432896255504327705659404893861121855470438146250812913391913092251648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1260274407449 : Int) * 35807693350695809701209342132195171953468328772678282856757923198978370432896255504327705659404893861121855470438146250812913391913092251648000000000000000000000 ≤ (41043239907303770069632634620015536870748912867401414994802468967592808845565055032218017393124514425901451353455675531123405998038796663403378029684309029854057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16792657524537563029353615891720662643481100129550629313379126653295034369548522609628542276414812409074223241944119286330137027969351789318268820649591787487232 rfl
  have hInt115 : (41043239907303770069632634620015536870748912867401414994802468967592808845565055032218017393124514425901451353455675531123405998038796663403378029684309029854057 : Int) * 1099511627776 < ((1260274407449 : Int)+1) * 35807693350695809701209342132195171953468328772678282856757923198978370432896255504327705659404893861121855470438146250812913391913092251648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19015035826158246671855726240474509309987228643127653543378796545683336063347732894699163382990081452047632228494026964482776363943740462329731179350408212512767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P03LogY) * q11EdgeS002G029082P03LogP6) / ((1 : Rat) - (q11EdgeS002G029082P03LogY ^ 2))))) + ((q11EdgeS002G029082P03LogK : Rat) * L2.lo))) = N3.frac (1260274407449) 1099511627776 := root129_rdn_cert (1260274407449 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35807693350695809701209342132195171953468328772678282856757923198978370432896255504327705659404893861121855470438146250812913391913092251648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1260274407456 : Int)-1) * 35807693350695809701209342132195171953468328772678282856757923198978370432896255504327705659404893861121855470438146250812913391913092251648000000000000000000000 < (41043239907491905867424921250331773094328877695007535958874969081179357609580120522913878738454625802880786163724833675679942811006305651653074978956415507326103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8803994693896164858264402928691832624704410081993946140322712439630362834421680333970324489910640395085282629840946668625729346825948112305360218332362784636927 rfl
  have hInt119 : (41043239907491905867424921250331773094328877695007535958874969081179357609580120522913878738454625802880786163724833675679942811006305651653074978956415507326103 : Int) * 1099511627776 ≤ (1260274407456 : Int) * 35807693350695809701209342132195171953468328772678282856757923198978370432896255504327705659404893861121855470438146250812913391913092251648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27003698656799644842944939203503339328763918690684336716435210759348007598474575170357381169494253466036572840597199582187184045087144139342639781667637215363072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P03LogY) * q11EdgeS002G029082P03LogP6) / ((1 : Rat) - (q11EdgeS002G029082P03LogY ^ 2))))) + ((q11EdgeS002G029082P03LogUp - q11EdgeS002G029082P03LogDown) / q11EdgeS002G029082P03LogDown)) + ((q11EdgeS002G029082P03LogK : Rat) * L2.hi))) = N3.frac (1260274407456) 1099511627776 := root129_rup_cert (1260274407456 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G029082P03LogPositive.lo = N3.frac (1260274407449) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G029082P03LogPositive.hi = N3.frac (39383575233) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1260274407449 : Int) * 1099511627776 = (1260274407449 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P03LogY) * q11EdgeS002G029082P03LogP6) / ((1 : Rat) - (q11EdgeS002G029082P03LogY ^ 2))))) + ((q11EdgeS002G029082P03LogK : Rat) * L2.lo))) = q11EdgeS002G029082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1260274407456 : Int) * 34359738368 = (39383575233 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G029082P03LogY * q11EdgeS002G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P03LogY) * q11EdgeS002G029082P03LogP6) / ((1 : Rat) - (q11EdgeS002G029082P03LogY ^ 2))))) + ((q11EdgeS002G029082P03LogUp - q11EdgeS002G029082P03LogDown) / q11EdgeS002G029082P03LogDown)) + ((q11EdgeS002G029082P03LogK : Rat) * L2.hi))) = q11EdgeS002G029082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G029082P03LogValue : QI := ⟨((1260274407449 : Rat) / 1099511627776), ((39383575233 : Rat) / 34359738368)⟩
theorem q11EdgeS002G029082P03LogValue_exact : logI q11EdgeS002G029082P03LogArgument = q11EdgeS002G029082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082P03LogArgument q11EdgeS002G029082P03LogK q11EdgeS002G029082P03LogPositive q11EdgeS002G029082P03LogValue q11EdgeS002G029082P03LogK_exact q11EdgeS002G029082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P03LogArgument = N3.frac (76079541707559020935685060132391046081) (24180983005940732088312957162376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24180983005940732088312957162376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24180983005940732088312957162376562499 rfl
  have hInt7 : (0 : Int) * 24180983005940732088312957162376562500 < (76079541707559020935685060132391046081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76079541707559020935685060132391046080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P03LogPositive.lo = N3.frac (1260274407449) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G029082P03LogPositive.hi = N3.frac (39383575233) (34359738368) := rfl
  have hBridge11 : q11EdgeS002G029082P03LogValue.lo = N3.frac (1260274407449) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G029082P03LogValue.hi = N3.frac (39383575233) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1260274407449 : Int) * 1099511627776 = (1260274407449 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G029082P03LogPositive.lo = q11EdgeS002G029082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39383575233 : Int) * 34359738368 = (39383575233 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS002G029082P03LogPositive.hi = q11EdgeS002G029082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082P03AtanMagnitude : Rat := ((8671417326592665759 : Rat) / 941309330468750000)
def q11EdgeS002G029082P03AtanReduced : Rat := ((941309330468750000 : Rat) / 8671417326592665759)
def q11EdgeS002G029082P03AtanRatio : Rat := ((941309330468750000 : Rat) / 8671417326592665759)
def q11EdgeS002G029082P03AtanDown : Rat := ((119355408141 : Rat) / 1099511627776)
def q11EdgeS002G029082P03AtanUp : Rat := ((59677704071 : Rat) / 549755813888)
def q11EdgeS002G029082P03AtanIndex : Nat := 0
theorem q11EdgeS002G029082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082P03AtanArgument = q11EdgeS002G029082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082P03AtanArgument = N3.frac (8671417326592665759) (941309330468750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (941309330468750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 941309330468749999 rfl
  have hInt5 : (0 : Int) * 941309330468750000 ≤ (8671417326592665759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8671417326592665759 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082P03AtanMagnitude = N3.frac (8671417326592665759) (941309330468750000) := rfl
  have hInt8 : (941309330468750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (941309330468750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8671417326592665759 : Int) * 941309330468750000 = (8671417326592665759 : Int) * 941309330468750000 := rfl
  have hBridge11 : q11EdgeS002G029082P03AtanArgument = q11EdgeS002G029082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082P03AtanMagnitude = q11EdgeS002G029082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G029082P03AtanMagnitude = N3.frac (8671417326592665759) (941309330468750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (941309330468750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 941309330468749999 rfl
  have hInt5 : (1 : Int) * 941309330468750000 < (8671417326592665759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7730107996123915758 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (941309330468750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8671417326592665759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8671417326592665759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 941309330468750000 * (8671417326592665759 : Int) = (941309330468750000 : Int) * 1 * (8671417326592665759 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082P03AtanMagnitude) = N3.frac (941309330468750000) (8671417326592665759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082P03AtanReduced = N3.frac (941309330468750000) (8671417326592665759) := rfl
  have hInt14 : (8671417326592665759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8671417326592665759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (941309330468750000 : Int) * 8671417326592665759 = (941309330468750000 : Int) * 8671417326592665759 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082P03AtanMagnitude) = q11EdgeS002G029082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082P03AtanIndex_exact : atIdx q11EdgeS002G029082P03AtanReduced = q11EdgeS002G029082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G029082P03AtanReduced = N3.frac (941309330468750000) (8671417326592665759) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8671417326592665759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8671417326592665758 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (941309330468750000 : Int) * 8 < (1 : Int) * 8671417326592665759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1140942682842665758 rfl
  have hBridge13 : q11EdgeS002G029082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G029082P03AtanIndex]
theorem q11EdgeS002G029082P03AtanRatio_exact : (q11EdgeS002G029082P03AtanReduced - (q11EdgeS002G029082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082P03AtanReduced * ((q11EdgeS002G029082P03AtanIndex : Rat) / 4)) = q11EdgeS002G029082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G029082P03AtanReduced = N3.frac (941309330468750000) (8671417326592665759) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G029082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G029082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G029082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8671417326592665759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8671417326592665759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((941309330468750000 : Int) * 1 - (0 : Int) * 8671417326592665759) * (8671417326592665759 : Int) = (941309330468750000 : Int) * 8671417326592665759 * 1 := rfl
  have hBridge16 : (q11EdgeS002G029082P03AtanReduced - ((q11EdgeS002G029082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (941309330468750000) (8671417326592665759) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8671417326592665759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (941309330468750000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8671417326592665759 * 1 := rfl
  have hBridge22 : (q11EdgeS002G029082P03AtanReduced * ((q11EdgeS002G029082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082P03AtanReduced * ((q11EdgeS002G029082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8671417326592665759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8671417326592665759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (941309330468750000 : Int) * 1 * (8671417326592665759 : Int) = (941309330468750000 : Int) * 8671417326592665759 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P03AtanReduced - ((q11EdgeS002G029082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P03AtanReduced * ((q11EdgeS002G029082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (941309330468750000) (8671417326592665759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082P03AtanRatio = N3.frac (941309330468750000) (8671417326592665759) := rfl
  have hInt35 : (8671417326592665759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8671417326592665759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (941309330468750000 : Int) * 8671417326592665759 = (941309330468750000 : Int) * 8671417326592665759 := rfl
  have hBridge38 : ((q11EdgeS002G029082P03AtanReduced - ((q11EdgeS002G029082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P03AtanReduced * ((q11EdgeS002G029082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082P03AtanDown_exact : rdn q11EdgeS002G029082P03AtanRatio = q11EdgeS002G029082P03AtanDown := by
  have hBridge1 : q11EdgeS002G029082P03AtanRatio = N3.frac (941309330468750000) (8671417326592665759) := rfl
  have hInt2 : 0 < (8671417326592665759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (119355408141 : Int) * 8671417326592665759 ≤ (941309330468750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8025311077359455981 rfl
  have hInt4 : (941309330468750000 : Int) * 1099511627776 < ((119355408141 : Int)+1) * 8671417326592665759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646106249233209777 rfl
  have hBridge5 : (rdn q11EdgeS002G029082P03AtanRatio) = N3.frac (119355408141) 1099511627776 := root129_rdn_cert (119355408141 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119355408141 : Int) * 1099511627776 = (119355408141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082P03AtanRatio) = q11EdgeS002G029082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082P03AtanUp_exact : rup q11EdgeS002G029082P03AtanRatio = q11EdgeS002G029082P03AtanUp := by
  have hBridge1 : q11EdgeS002G029082P03AtanRatio = N3.frac (941309330468750000) (8671417326592665759) := rfl
  have hInt2 : 0 < (8671417326592665759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((119355408142 : Int)-1) * 8671417326592665759 < (941309330468750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8025311077359455980 rfl
  have hInt4 : (941309330468750000 : Int) * 1099511627776 ≤ (119355408142 : Int) * 8671417326592665759 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 646106249233209778 rfl
  have hBridge5 : (rup q11EdgeS002G029082P03AtanRatio) = N3.frac (119355408142) 1099511627776 := root129_rup_cert (119355408142 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P03AtanUp = N3.frac (59677704071) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119355408142 : Int) * 549755813888 = (59677704071 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082P03AtanRatio) = q11EdgeS002G029082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082P03AtanH0 : Rat := ((990288570985136574545867225675472742228096961797501592121872189393259766433574914701683769223216704173146699262445133224837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G029082P03AtanH1 : Rat := ((816589233930182365227766422539149912324538618443494674463359747410258815320434580064159737515488649 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G029082P03AtanH2 : Rat := ((134912510550188808320506173702859368827205874916038697975422926644269252277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G029082P03AtanH3 : Rat := ((15930594722825610738856884459545583429293463093495 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G029082P03AtanH4 : Rat := ((13169972594688378720085007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G029082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P03AtanP1 : Rat := ((14245713452504689075881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G029082P03AtanP2 : Rat := ((202940351770873068218965531965737617775926161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G029082P03AtanP3 : Rat := ((2891030099278360268305637950900625169538525317186268344723982022841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G029082P03AtanP4 : Rat := ((41184786376885703675852907133378911124006949711762557041674464107833834986258081324197921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G029082P03AtanP5 : Rat := ((586706665327732522498490450690209320888010559114532479922350322174919876139903545575755133697810885513031443401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G029082P03AtanP6 : Rat := ((8358055034933445629152114533871969794046461548269359197292829418993160147284400707515296895062066259209713732678876460004946245711281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G029082P03AtanH6_exact : hsum (-q11EdgeS002G029082P03AtanDown ^ 2) 6 0 = q11EdgeS002G029082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119355408141 : Int) * (119355408141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03AtanDown ^ 2) = (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) := pow_two q11EdgeS002G029082P03AtanDown
  have hBridge8 : (q11EdgeS002G029082P03AtanDown ^ 2) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P03AtanDown ^ 2)) = N3.frac (-14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082P03AtanH5_exact : hsum (-q11EdgeS002G029082P03AtanDown ^ 2) 5 1 = q11EdgeS002G029082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119355408141 : Int) * (119355408141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03AtanDown ^ 2) = (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) := pow_two q11EdgeS002G029082P03AtanDown
  have hBridge8 : (q11EdgeS002G029082P03AtanDown ^ 2) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P03AtanDown ^ 2)) = N3.frac (-14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14245713452504689075881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH6)) = q11EdgeS002G029082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P03AtanDown ^ 2) 5 0 q11EdgeS002G029082P03AtanH6 q11EdgeS002G029082P03AtanH5 q11EdgeS002G029082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7306c37afedb92de : q11EdgeS002G029082P03AtanH4 = N3.frac (13169972594688378720085007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanH4_exact : hsum (-q11EdgeS002G029082P03AtanDown ^ 2) 4 2 = q11EdgeS002G029082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119355408141 : Int) * (119355408141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03AtanDown ^ 2) = (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) := pow_two q11EdgeS002G029082P03AtanDown
  have hBridge8 : (q11EdgeS002G029082P03AtanDown ^ 2) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P03AtanDown ^ 2)) = N3.frac (-14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P03AtanH4 = N3.frac (13169972594688378720085007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7306c37afedb92de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14245713452504689075881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14245713452504689075881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH5) = N3.frac (-14245713452504689075881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14245713452504689075881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13169972594688378720085007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH5)) = N3.frac (13169972594688378720085007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13169972594688378720085007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13169972594688378720085007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH5)) = q11EdgeS002G029082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P03AtanDown ^ 2) 4 1 q11EdgeS002G029082P03AtanH5 q11EdgeS002G029082P03AtanH4 q11EdgeS002G029082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_35632542000628a4 : q11EdgeS002G029082P03AtanH3 = N3.frac (15930594722825610738856884459545583429293463093495) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanH3_exact : hsum (-q11EdgeS002G029082P03AtanDown ^ 2) 3 3 = q11EdgeS002G029082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119355408141 : Int) * (119355408141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03AtanDown ^ 2) = (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) := pow_two q11EdgeS002G029082P03AtanDown
  have hBridge8 : (q11EdgeS002G029082P03AtanDown ^ 2) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P03AtanDown ^ 2)) = N3.frac (-14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P03AtanH3 = N3.frac (15930594722825610738856884459545583429293463093495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_35632542000628a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P03AtanH4 = N3.frac (13169972594688378720085007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7306c37afedb92de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14245713452504689075881 : Int) * (13169972594688378720085007 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-20846183973474480197664100047647112417399268463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH4) = N3.frac (-20846183973474480197664100047647112417399268463) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-20846183973474480197664100047647112417399268463 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15930594722825610738856884459545583429293463093495 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH4)) = N3.frac (15930594722825610738856884459545583429293463093495) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15930594722825610738856884459545583429293463093495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15930594722825610738856884459545583429293463093495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH4)) = q11EdgeS002G029082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P03AtanDown ^ 2) 3 2 q11EdgeS002G029082P03AtanH4 q11EdgeS002G029082P03AtanH3 q11EdgeS002G029082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c4705ec02e6b531a : q11EdgeS002G029082P03AtanH2 = N3.frac (134912510550188808320506173702859368827205874916038697975422926644269252277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanH2_exact : hsum (-q11EdgeS002G029082P03AtanDown ^ 2) 2 4 = q11EdgeS002G029082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119355408141 : Int) * (119355408141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03AtanDown ^ 2) = (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) := pow_two q11EdgeS002G029082P03AtanDown
  have hBridge8 : (q11EdgeS002G029082P03AtanDown ^ 2) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P03AtanDown ^ 2)) = N3.frac (-14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P03AtanH2 = N3.frac (134912510550188808320506173702859368827205874916038697975422926644269252277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c4705ec02e6b531a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P03AtanH3 = N3.frac (15930594722825610738856884459545583429293463093495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_35632542000628a4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14245713452504689075881 : Int) * (15930594722825610738856884459545583429293463093495 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-226942687549357011481546770869071378302077028676792359988150171052494095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH3) = N3.frac (-226942687549357011481546770869071378302077028676792359988150171052494095) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-226942687549357011481546770869071378302077028676792359988150171052494095 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134912510550188808320506173702859368827205874916038697975422926644269252277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH3)) = N3.frac (134912510550188808320506173702859368827205874916038697975422926644269252277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134912510550188808320506173702859368827205874916038697975422926644269252277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134912510550188808320506173702859368827205874916038697975422926644269252277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH3)) = q11EdgeS002G029082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P03AtanDown ^ 2) 2 3 q11EdgeS002G029082P03AtanH3 q11EdgeS002G029082P03AtanH2 q11EdgeS002G029082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ea244491206721b1 : q11EdgeS002G029082P03AtanH1 = N3.frac (816589233930182365227766422539149912324538618443494674463359747410258815320434580064159737515488649) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanH1_exact : hsum (-q11EdgeS002G029082P03AtanDown ^ 2) 1 5 = q11EdgeS002G029082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119355408141 : Int) * (119355408141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03AtanDown ^ 2) = (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) := pow_two q11EdgeS002G029082P03AtanDown
  have hBridge8 : (q11EdgeS002G029082P03AtanDown ^ 2) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P03AtanDown ^ 2)) = N3.frac (-14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P03AtanH1 = N3.frac (816589233930182365227766422539149912324538618443494674463359747410258815320434580064159737515488649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea244491206721b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P03AtanH2 = N3.frac (134912510550188808320506173702859368827205874916038697975422926644269252277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c4705ec02e6b531a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14245713452504689075881 : Int) * (134912510550188808320506173702859368827205874916038697975422926644269252277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1921924966456005498105644778709217265834207554605547322083757200431926368370677231560221985031037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH2) = N3.frac (-1921924966456005498105644778709217265834207554605547322083757200431926368370677231560221985031037) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1921924966456005498105644778709217265834207554605547322083757200431926368370677231560221985031037 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816589233930182365227766422539149912324538618443494674463359747410258815320434580064159737515488649 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH2)) = N3.frac (816589233930182365227766422539149912324538618443494674463359747410258815320434580064159737515488649) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816589233930182365227766422539149912324538618443494674463359747410258815320434580064159737515488649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816589233930182365227766422539149912324538618443494674463359747410258815320434580064159737515488649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH2)) = q11EdgeS002G029082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P03AtanDown ^ 2) 1 4 q11EdgeS002G029082P03AtanH2 q11EdgeS002G029082P03AtanH1 q11EdgeS002G029082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_baf803dc2bd930d4 : q11EdgeS002G029082P03AtanH0 = N3.frac (990288570985136574545867225675472742228096961797501592121872189393259766433574914701683769223216704173146699262445133224837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanH0_exact : hsum (-q11EdgeS002G029082P03AtanDown ^ 2) 0 6 = q11EdgeS002G029082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119355408141 : Int) * (119355408141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P03AtanDown ^ 2) = (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) := pow_two q11EdgeS002G029082P03AtanDown
  have hBridge8 : (q11EdgeS002G029082P03AtanDown ^ 2) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P03AtanDown ^ 2)) = N3.frac (-14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P03AtanH0 = N3.frac (990288570985136574545867225675472742228096961797501592121872189393259766433574914701683769223216704173146699262445133224837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_baf803dc2bd930d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P03AtanH1 = N3.frac (816589233930182365227766422539149912324538618443494674463359747410258815320434580064159737515488649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea244491206721b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14245713452504689075881 : Int) * (816589233930182365227766422539149912324538618443494674463359747410258815320434580064159737515488649 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3877632078323232471661655545686829388839768441749460317931662874889568042908945230729691789636360929676021947062651724923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH1) = N3.frac (-3877632078323232471661655545686829388839768441749460317931662874889568042908945230729691789636360929676021947062651724923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3877632078323232471661655545686829388839768441749460317931662874889568042908945230729691789636360929676021947062651724923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990288570985136574545867225675472742228096961797501592121872189393259766433574914701683769223216704173146699262445133224837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH1)) = N3.frac (990288570985136574545867225675472742228096961797501592121872189393259766433574914701683769223216704173146699262445133224837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990288570985136574545867225675472742228096961797501592121872189393259766433574914701683769223216704173146699262445133224837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990288570985136574545867225675472742228096961797501592121872189393259766433574914701683769223216704173146699262445133224837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P03AtanDown ^ 2)) * q11EdgeS002G029082P03AtanH1)) = q11EdgeS002G029082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P03AtanDown ^ 2) 0 5 q11EdgeS002G029082P03AtanH1 q11EdgeS002G029082P03AtanH0 q11EdgeS002G029082P03AtanH1_exact hBridge33
theorem q11EdgeS002G029082P03AtanP0_exact : (q11EdgeS002G029082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G029082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cf419845f71f2957 : q11EdgeS002G029082P03AtanP1 = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanP1_exact : (q11EdgeS002G029082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G029082P03AtanP1 = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf419845f71f2957
  have hBridge2 : q11EdgeS002G029082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119355408141 : Int) * (119355408141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P03AtanDown ^ 2) = (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) := pow_two q11EdgeS002G029082P03AtanDown
  have hBridge10 : (q11EdgeS002G029082P03AtanDown ^ 2) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14245713452504689075881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P03AtanP0 * (q11EdgeS002G029082P03AtanDown ^ 2)) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14245713452504689075881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14245713452504689075881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P03AtanP0 * (q11EdgeS002G029082P03AtanDown ^ 2)) = q11EdgeS002G029082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P03AtanDown ^ 2) 0 q11EdgeS002G029082P03AtanP0 q11EdgeS002G029082P03AtanP1 q11EdgeS002G029082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_13f4313332b3bd48 : q11EdgeS002G029082P03AtanP2 = N3.frac (202940351770873068218965531965737617775926161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanP2_exact : (q11EdgeS002G029082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G029082P03AtanP2 = N3.frac (202940351770873068218965531965737617775926161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13f4313332b3bd48
  have hBridge2 : q11EdgeS002G029082P03AtanP1 = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf419845f71f2957
  have hBridge3 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119355408141 : Int) * (119355408141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P03AtanDown ^ 2) = (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) := pow_two q11EdgeS002G029082P03AtanDown
  have hBridge10 : (q11EdgeS002G029082P03AtanDown ^ 2) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14245713452504689075881 : Int) * (14245713452504689075881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (202940351770873068218965531965737617775926161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P03AtanP1 * (q11EdgeS002G029082P03AtanDown ^ 2)) = N3.frac (202940351770873068218965531965737617775926161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (202940351770873068218965531965737617775926161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (202940351770873068218965531965737617775926161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P03AtanP1 * (q11EdgeS002G029082P03AtanDown ^ 2)) = q11EdgeS002G029082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P03AtanDown ^ 2) 1 q11EdgeS002G029082P03AtanP1 q11EdgeS002G029082P03AtanP2 q11EdgeS002G029082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1aca1cd4661221da : q11EdgeS002G029082P03AtanP3 = N3.frac (2891030099278360268305637950900625169538525317186268344723982022841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanP3_exact : (q11EdgeS002G029082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G029082P03AtanP3 = N3.frac (2891030099278360268305637950900625169538525317186268344723982022841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1aca1cd4661221da
  have hBridge2 : q11EdgeS002G029082P03AtanP2 = N3.frac (202940351770873068218965531965737617775926161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13f4313332b3bd48
  have hBridge3 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119355408141 : Int) * (119355408141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P03AtanDown ^ 2) = (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) := pow_two q11EdgeS002G029082P03AtanDown
  have hBridge10 : (q11EdgeS002G029082P03AtanDown ^ 2) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (202940351770873068218965531965737617775926161 : Int) * (14245713452504689075881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2891030099278360268305637950900625169538525317186268344723982022841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P03AtanP2 * (q11EdgeS002G029082P03AtanDown ^ 2)) = N3.frac (2891030099278360268305637950900625169538525317186268344723982022841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2891030099278360268305637950900625169538525317186268344723982022841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2891030099278360268305637950900625169538525317186268344723982022841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P03AtanP2 * (q11EdgeS002G029082P03AtanDown ^ 2)) = q11EdgeS002G029082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P03AtanDown ^ 2) 2 q11EdgeS002G029082P03AtanP2 q11EdgeS002G029082P03AtanP3 q11EdgeS002G029082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d08af6a53235bdfd : q11EdgeS002G029082P03AtanP4 = N3.frac (41184786376885703675852907133378911124006949711762557041674464107833834986258081324197921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanP4_exact : (q11EdgeS002G029082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G029082P03AtanP4 = N3.frac (41184786376885703675852907133378911124006949711762557041674464107833834986258081324197921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d08af6a53235bdfd
  have hBridge2 : q11EdgeS002G029082P03AtanP3 = N3.frac (2891030099278360268305637950900625169538525317186268344723982022841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1aca1cd4661221da
  have hBridge3 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119355408141 : Int) * (119355408141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P03AtanDown ^ 2) = (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) := pow_two q11EdgeS002G029082P03AtanDown
  have hBridge10 : (q11EdgeS002G029082P03AtanDown ^ 2) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2891030099278360268305637950900625169538525317186268344723982022841 : Int) * (14245713452504689075881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (41184786376885703675852907133378911124006949711762557041674464107833834986258081324197921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P03AtanP3 * (q11EdgeS002G029082P03AtanDown ^ 2)) = N3.frac (41184786376885703675852907133378911124006949711762557041674464107833834986258081324197921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41184786376885703675852907133378911124006949711762557041674464107833834986258081324197921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (41184786376885703675852907133378911124006949711762557041674464107833834986258081324197921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P03AtanP3 * (q11EdgeS002G029082P03AtanDown ^ 2)) = q11EdgeS002G029082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P03AtanDown ^ 2) 3 q11EdgeS002G029082P03AtanP3 q11EdgeS002G029082P03AtanP4 q11EdgeS002G029082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_333948289ba7a8ee : q11EdgeS002G029082P03AtanP5 = N3.frac (586706665327732522498490450690209320888010559114532479922350322174919876139903545575755133697810885513031443401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanP5_exact : (q11EdgeS002G029082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G029082P03AtanP5 = N3.frac (586706665327732522498490450690209320888010559114532479922350322174919876139903545575755133697810885513031443401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_333948289ba7a8ee
  have hBridge2 : q11EdgeS002G029082P03AtanP4 = N3.frac (41184786376885703675852907133378911124006949711762557041674464107833834986258081324197921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d08af6a53235bdfd
  have hBridge3 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119355408141 : Int) * (119355408141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P03AtanDown ^ 2) = (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) := pow_two q11EdgeS002G029082P03AtanDown
  have hBridge10 : (q11EdgeS002G029082P03AtanDown ^ 2) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41184786376885703675852907133378911124006949711762557041674464107833834986258081324197921 : Int) * (14245713452504689075881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (586706665327732522498490450690209320888010559114532479922350322174919876139903545575755133697810885513031443401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P03AtanP4 * (q11EdgeS002G029082P03AtanDown ^ 2)) = N3.frac (586706665327732522498490450690209320888010559114532479922350322174919876139903545575755133697810885513031443401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (586706665327732522498490450690209320888010559114532479922350322174919876139903545575755133697810885513031443401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (586706665327732522498490450690209320888010559114532479922350322174919876139903545575755133697810885513031443401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P03AtanP4 * (q11EdgeS002G029082P03AtanDown ^ 2)) = q11EdgeS002G029082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P03AtanDown ^ 2) 4 q11EdgeS002G029082P03AtanP4 q11EdgeS002G029082P03AtanP5 q11EdgeS002G029082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_04fb83395d41d747 : q11EdgeS002G029082P03AtanP6 = N3.frac (8358055034933445629152114533871969794046461548269359197292829418993160147284400707515296895062066259209713732678876460004946245711281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanP6_exact : (q11EdgeS002G029082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G029082P03AtanP6 = N3.frac (8358055034933445629152114533871969794046461548269359197292829418993160147284400707515296895062066259209713732678876460004946245711281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_04fb83395d41d747
  have hBridge2 : q11EdgeS002G029082P03AtanP5 = N3.frac (586706665327732522498490450690209320888010559114532479922350322174919876139903545575755133697810885513031443401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_333948289ba7a8ee
  have hBridge3 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119355408141 : Int) * (119355408141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14245713452504689075881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P03AtanDown ^ 2) = (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanDown) := pow_two q11EdgeS002G029082P03AtanDown
  have hBridge10 : (q11EdgeS002G029082P03AtanDown ^ 2) = N3.frac (14245713452504689075881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (586706665327732522498490450690209320888010559114532479922350322174919876139903545575755133697810885513031443401 : Int) * (14245713452504689075881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8358055034933445629152114533871969794046461548269359197292829418993160147284400707515296895062066259209713732678876460004946245711281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P03AtanP5 * (q11EdgeS002G029082P03AtanDown ^ 2)) = N3.frac (8358055034933445629152114533871969794046461548269359197292829418993160147284400707515296895062066259209713732678876460004946245711281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8358055034933445629152114533871969794046461548269359197292829418993160147284400707515296895062066259209713732678876460004946245711281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8358055034933445629152114533871969794046461548269359197292829418993160147284400707515296895062066259209713732678876460004946245711281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P03AtanP5 * (q11EdgeS002G029082P03AtanDown ^ 2)) = q11EdgeS002G029082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P03AtanDown ^ 2) 5 q11EdgeS002G029082P03AtanP5 q11EdgeS002G029082P03AtanP6 q11EdgeS002G029082P03AtanP5_exact hBridge19
def q11EdgeS002G029082P03AtanSeries : QI := ⟨((1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811 : Rat) / (5005 * 2 ^ 520)), ((1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G029082P03AtanShifted : QI := ⟨((1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811 : Rat) / (5005 * 2 ^ 520)), ((1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G029082P03AtanPositive : QI := ⟨((479266703758711788635011569651351641099663061105948404921485988192789131933285822174302526124341642246036620953616293561470048922764351019269701899498723503965249447145562423 : Rat) / (95462799072265625 * 2 ^ 520)), ((479266703759024450520541966615055656606893012976678039329773610929725228148002211017674589667790783233752107775805059077390236269091960867739088308610675323857271246786076361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G029082P03AtanValue : QI := ⟨((201027368777 : Rat) / 137438953472), ((804109475109 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_54f265e6e4b8ffa1 : q11EdgeS002G029082P03AtanSeries.lo = N3.frac (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f920f4ad9e222eb9 : q11EdgeS002G029082P03AtanSeries.hi = N3.frac (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanSeries_exact : atser q11EdgeS002G029082P03AtanRatio = q11EdgeS002G029082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082P03AtanRatio q11EdgeS002G029082P03AtanDown q11EdgeS002G029082P03AtanUp q11EdgeS002G029082P03AtanH0 q11EdgeS002G029082P03AtanP6 q11EdgeS002G029082P03AtanSeries
    q11EdgeS002G029082P03AtanDown_exact q11EdgeS002G029082P03AtanUp_exact q11EdgeS002G029082P03AtanH0_exact q11EdgeS002G029082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P03AtanDown = N3.frac (119355408141) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082P03AtanUp = N3.frac (59677704071) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G029082P03AtanH0 = N3.frac (990288570985136574545867225675472742228096961797501592121872189393259766433574914701683769223216704173146699262445133224837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_baf803dc2bd930d4
  have hBridge7 : q11EdgeS002G029082P03AtanP6 = N3.frac (8358055034933445629152114533871969794046461548269359197292829418993160147284400707515296895062066259209713732678876460004946245711281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_04fb83395d41d747
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (119355408141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119355408141 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G029082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (119355408141 : Int) * (990288570985136574545867225675472742228096961797501592121872189393259766433574914701683769223216704173146699262445133224837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (118196296567298626299548654445291403561754998593062887521803365378069770577113665909918727535552284259474782222736122549669539653198017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanH0) = N3.frac (118196296567298626299548654445291403561754998593062887521803365378069770577113665909918727535552284259474782222736122549669539653198017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (119355408141 : Int) * (8358055034933445629152114533871969794046461548269359197292829418993160147284400707515296895062066259209713732678876460004946245711281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (997579069959421415838883157963466923808039130010552139197417797596620526666505319248077426910922965894760482675659869173207622035635614602938621 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanP6) = N3.frac (997579069959421415838883157963466923808039130010552139197417797596620526666505319248077426910922965894760482675659869173207622035635614602938621) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (997579069959421415838883157963466923808039130010552139197417797596620526666505319248077426910922965894760482675659869173207622035635614602938621 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (997579069959421415838883157963466923808039130010552139197417797596620526666505319248077426910922965894760482675659869173207622035635614602938621 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanP6) / (13 : Rat)) = N3.frac (997579069959421415838883157963466923808039130010552139197417797596620526666505319248077426910922965894760482675659869173207622035635614602938621) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((118196296567298626299548654445291403561754998593062887521803365378069770577113665909918727535552284259474782222736122549669539653198017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (997579069959421415838883157963466923808039130010552139197417797596620526666505319248077426910922965894760482675659869173207622035635614602938621 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanH0) - ((q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanP6) / (13 : Rat))) = N3.frac (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((118196296567298626299548654445291403561754998593062887521803365378069770577113665909918727535552284259474782222736122549669539653198017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (997579069959421415838883157963466923808039130010552139197417797596620526666505319248077426910922965894760482675659869173207622035635614602938621 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1857577211139842612122080044759136909838022662640940336974734176042365084742527878708158780531589307712377585028636919138914803146029611355525864968323502457981 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanH0) + ((q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanP6) / (13 : Rat))) = N3.frac (1857577211139842612122080044759136909838022662640940336974734176042365084742527878708158780531589307712377585028636919138914803146029611355525864968323502457981) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59677704071 : Int) * 1099511627776 - (119355408141 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G029082P03AtanUp - q11EdgeS002G029082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1857577211139842612122080044759136909838022662640940336974734176042365084742527878708158780531589307712377585028636919138914803146029611355525864968323502457981 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanH0) + ((q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P03AtanUp - q11EdgeS002G029082P03AtanDown)) = N3.frac (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G029082P03AtanSeries.lo = N3.frac (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54f265e6e4b8ffa1
  have hBridge52 : q11EdgeS002G029082P03AtanSeries.hi = N3.frac (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f920f4ad9e222eb9
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanH0) - ((q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanP6) / (13 : Rat))) = q11EdgeS002G029082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanH0) + ((q11EdgeS002G029082P03AtanDown * q11EdgeS002G029082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P03AtanUp - q11EdgeS002G029082P03AtanDown)) = q11EdgeS002G029082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_49583dbf2f524c5b : q11EdgeS002G029082P03AtanShifted.lo = N3.frac (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a950b2eaab8a42a : q11EdgeS002G029082P03AtanShifted.hi = N3.frac (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanShifted_exact : atanS q11EdgeS002G029082P03AtanReduced = q11EdgeS002G029082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082P03AtanReduced q11EdgeS002G029082P03AtanRatio q11EdgeS002G029082P03AtanIndex q11EdgeS002G029082P03AtanSeries q11EdgeS002G029082P03AtanShifted
    q11EdgeS002G029082P03AtanIndex_exact q11EdgeS002G029082P03AtanRatio_exact q11EdgeS002G029082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P03AtanSeries.lo = N3.frac (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54f265e6e4b8ffa1
  have hBridge5 : q11EdgeS002G029082P03AtanSeries.hi = N3.frac (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f920f4ad9e222eb9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G029082P03AtanSeries.lo) = N3.frac (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G029082P03AtanSeries.hi) = N3.frac (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G029082P03AtanShifted.lo = N3.frac (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49583dbf2f524c5b
  have hBridge17 : q11EdgeS002G029082P03AtanShifted.hi = N3.frac (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a950b2eaab8a42a
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G029082P03AtanSeries.lo) = q11EdgeS002G029082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G029082P03AtanSeries.hi) = q11EdgeS002G029082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G029082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a1b9b1fb31afb965 : q11EdgeS002G029082P03AtanPositive.lo = N3.frac (479266703758711788635011569651351641099663061105948404921485988192789131933285822174302526124341642246036620953616293561470048922764351019269701899498723503965249447145562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce392acdbbf206c6 : q11EdgeS002G029082P03AtanPositive.hi = N3.frac (479266703759024450520541966615055656606893012976678039329773610929725228148002211017674589667790783233752107775805059077390236269091960867739088308610675323857271246786076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P03AtanPositive_exact : atanP q11EdgeS002G029082P03AtanMagnitude = q11EdgeS002G029082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082P03AtanMagnitude q11EdgeS002G029082P03AtanReduced q11EdgeS002G029082P03AtanShifted q11EdgeS002G029082P03AtanPositive
    q11EdgeS002G029082P03AtanReduced_exact q11EdgeS002G029082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P03AtanMagnitude = N3.frac (8671417326592665759) (941309330468750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (941309330468750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 941309330468749999 rfl
  have hInt7 : (1 : Int) * 941309330468750000 < (8671417326592665759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7730107996123915758 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082P03AtanShifted.lo = N3.frac (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49583dbf2f524c5b
  have hBridge24 : q11EdgeS002G029082P03AtanShifted.hi = N3.frac (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a950b2eaab8a42a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1857577211155466963616411585877201803973137460001212070678772356652415165325452864260951707460291439758210362344291852929177443293621328473800702836281484788861 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479266703758711788635011569651351641099663061105948404921485988192789131933285822174302526124341642246036620953616293561470048922764351019269701899498723503965249447145562423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P03AtanShifted.hi) = N3.frac (479266703758711788635011569651351641099663061105948404921485988192789131933285822174302526124341642246036620953616293561470048922764351019269701899498723503965249447145562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1857577211139074476238211290268940969806390793109608146844626050895183073038378480902625571435768288093656174344897953567254545046766241486558425545079239719811 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479266703759024450520541966615055656606893012976678039329773610929725228148002211017674589667790783233752107775805059077390236269091960867739088308610675323857271246786076361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P03AtanShifted.lo) = N3.frac (479266703759024450520541966615055656606893012976678039329773610929725228148002211017674589667790783233752107775805059077390236269091960867739088308610675323857271246786076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082P03AtanPositive.lo = N3.frac (479266703758711788635011569651351641099663061105948404921485988192789131933285822174302526124341642246036620953616293561470048922764351019269701899498723503965249447145562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1b9b1fb31afb965
  have hBridge46 : q11EdgeS002G029082P03AtanPositive.hi = N3.frac (479266703759024450520541966615055656606893012976678039329773610929725228148002211017674589667790783233752107775805059077390236269091960867739088308610675323857271246786076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce392acdbbf206c6
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (479266703758711788635011569651351641099663061105948404921485988192789131933285822174302526124341642246036620953616293561470048922764351019269701899498723503965249447145562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479266703758711788635011569651351641099663061105948404921485988192789131933285822174302526124341642246036620953616293561470048922764351019269701899498723503965249447145562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P03AtanShifted.hi) = q11EdgeS002G029082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (479266703759024450520541966615055656606893012976678039329773610929725228148002211017674589667790783233752107775805059077390236269091960867739088308610675323857271246786076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479266703759024450520541966615055656606893012976678039329773610929725228148002211017674589667790783233752107775805059077390236269091960867739088308610675323857271246786076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P03AtanShifted.lo) = q11EdgeS002G029082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082P03AtanValue_exact : atanI q11EdgeS002G029082P03AtanArgument = q11EdgeS002G029082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082P03AtanArgument q11EdgeS002G029082P03AtanMagnitude q11EdgeS002G029082P03AtanPositive q11EdgeS002G029082P03AtanValue
    q11EdgeS002G029082P03AtanMagnitude_exact q11EdgeS002G029082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P03AtanArgument = N3.frac (8671417326592665759) (941309330468750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (941309330468750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 941309330468749999 rfl
  have hInt7 : (0 : Int) * 941309330468750000 ≤ (8671417326592665759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8671417326592665759 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P03AtanPositive.lo = N3.frac (479266703758711788635011569651351641099663061105948404921485988192789131933285822174302526124341642246036620953616293561470048922764351019269701899498723503965249447145562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1b9b1fb31afb965
  have hBridge10 : q11EdgeS002G029082P03AtanPositive.hi = N3.frac (479266703759024450520541966615055656606893012976678039329773610929725228148002211017674589667790783233752107775805059077390236269091960867739088308610675323857271246786076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce392acdbbf206c6
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1608218950216 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (479266703758711788635011569651351641099663061105948404921485988192789131933285822174302526124341642246036620953616293561470048922764351019269701899498723503965249447145562423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106675672145600154944987411298158926468683845237631059320420222406456959402925695857990008522223595831455819572430429131241249709173069486559128445009688568901416527748661248 rfl
  have hInt13 : (479266703758711788635011569651351641099663061105948404921485988192789131933285822174302526124341642246036620953616293561470048922764351019269701899498723503965249447145562423 : Int) * 1099511627776 < ((1608218950216 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 220990727704803646243332877354283748668202023571279726106857243539966033617182227085825327719599410299347937508738333976781397671070058358079057166686849031098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G029082P03AtanPositive.lo) = N3.frac (1608218950216) 1099511627776 := root129_rdn_cert (1608218950216 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1608218950218 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (479266703759024450520541966615055656606893012976678039329773610929725228148002211017674589667790783233752107775805059077390236269091960867739088308610675323857271246786076361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 122784650998236500446317203267666929459874633486422934175138144393802669743401268376046181152375925129699110040643297682766762590953694428534566939275616447319828135344603135 rfl
  have hInt17 : (479266703759024450520541966615055656606893012976678039329773610929725228148002211017674589667790783233752107775805059077390236269091960867739088308610675323857271246786076361 : Int) * 1099511627776 ≤ (1608218950218 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 204881748852167300742003085384775745677011235322487851252139321552620323276706654567769155089447081001104647040525465425255884789289433416103618672420921152680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G029082P03AtanPositive.hi) = N3.frac (1608218950218) 1099511627776 := root129_rup_cert (1608218950218 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082P03AtanValue.lo = N3.frac (201027368777) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G029082P03AtanValue.hi = N3.frac (804109475109) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1608218950216 : Int) * 137438953472 = (201027368777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082P03AtanPositive.lo) = q11EdgeS002G029082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1608218950218 : Int) * 549755813888 = (804109475109 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082P03AtanPositive.hi) = q11EdgeS002G029082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082P03 : EV := ⟨⟨((-519848200235 : Rat) / 1099511627776), ((-519848200227 : Rat) / 1099511627776)⟩, ⟨((1260274407449 : Rat) / 2199023255552), ((39383575233 : Rat) / 68719476736)⟩, ⟨((201027368777 : Rat) / 137438953472), ((804109475109 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G029082P03AtU_exact : edge q11EdgeS002G029082P03U q11EdgeS002G029082Y = q11EdgeS002G029082P03 := by
  refine q11Edge082_exact q11EdgeS002G029082P03U q11EdgeS002G029082Y q11EdgeS002G029082P03LogArgument q11EdgeS002G029082P03AtanArgument q11EdgeS002G029082P03LogValue q11EdgeS002G029082P03AtanValue q11EdgeS002G029082P03
    q11EdgeS002G029082P03LogArgument_exact q11EdgeS002G029082P03AtanArgument_exact q11EdgeS002G029082P03LogValue_exact q11EdgeS002G029082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P03U = N3.frac (8671417326592665759) (4917416293740111250) := rfl
  have hBridge5 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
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
  have hInt17 : 0 < (4917416293740111250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4917416293740111249 rfl
  have hInt18 : (0 : Int) * 4917416293740111250 ≤ (8671417326592665759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8671417326592665759 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082P03LogValue.lo = N3.frac (1260274407449) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G029082P03LogValue.hi = N3.frac (39383575233) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1260274407449 : Int) * (2199023255552 : Int) = (1260274407449 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.lo) = N3.frac (1260274407449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (39383575233 : Int) * (68719476736 : Int) = (39383575233 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.hi) = N3.frac (39383575233) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082P03AtanValue.lo = N3.frac (201027368777) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G029082P03AtanValue.hi = N3.frac (804109475109) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1260274407449 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-938748848103 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.lo) - (1 : Rat)) = N3.frac (-938748848103) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4917416293740111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10813512787164829359181660160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8671417326592665759 : Int) * (-938748848103 : Int) * (10813512787164829359181660160000 : Int) = (-8140283026759260731149340205177 : Int) * 4917416293740111250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.lo) - (1 : Rat))) = N3.frac (-8140283026759260731149340205177) (10813512787164829359181660160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67584454919780183494885376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (201027368777 : Int) * (67584454919780183494885376 : Int) = (18922893790937236852421875 : Int) * 3933933034992089 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082P03AtanValue.lo) = N3.frac (18922893790937236852421875) (67584454919780183494885376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10813512787164829359181660160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67584454919780183494885376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10813512787164829359181660160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8140283026759260731149340205177 : Int) * 67584454919780183494885376 + (18922893790937236852421875 : Int) * 10813512787164829359181660160000) * (10813512787164829359181660160000 : Int) = (-5112620020209302834761840205177 : Int) * 10813512787164829359181660160000 * 67584454919780183494885376 := rfl
  have hBridge57 : ((q11EdgeS002G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P03AtanValue.lo)) = N3.frac (-5112620020209302834761840205177) (10813512787164829359181660160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((39383575233 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-29335901503 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.hi) - (1 : Rat)) = N3.frac (-29335901503) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4917416293740111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (337922274598900917474426880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8671417326592665759 : Int) * (-29335901503 : Int) * (337922274598900917474426880000 : Int) = (-254383844584330025308224735777 : Int) * 4917416293740111250 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS002G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.hi) - (1 : Rat))) = N3.frac (-254383844584330025308224735777) (337922274598900917474426880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (804109475109 : Int) * (270337819679120733979541504 : Int) = (75691575163843078342734375 : Int) * 3933933034992089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082P03AtanValue.hi) = N3.frac (75691575163843078342734375) (270337819679120733979541504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (337922274598900917474426880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (337922274598900917474426880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-254383844584330025308224735777 : Int) * 270337819679120733979541504 + (75691575163843078342734375 : Int) * 337922274598900917474426880000) * (337922274598900917474426880000 : Int) = (-159769375629526177379806767027 : Int) * 337922274598900917474426880000 * 270337819679120733979541504 := rfl
  have hBridge77 : ((q11EdgeS002G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P03AtanValue.hi)) = N3.frac (-159769375629526177379806767027) (337922274598900917474426880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10813512787164829359181660160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-519848200235 : Int) * 10813512787164829359181660160000 ≤ (-5112620020209302834761840205177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5298574594352325312037045403648 rfl
  have hInt80 : (-5112620020209302834761840205177 : Int) * 1099511627776 < ((-519848200235 : Int)+1) * 10813512787164829359181660160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5514938192812504047144614756351 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P03AtanValue.lo))) = N3.frac (-519848200235) 1099511627776 := root129_rdn_cert (-519848200235 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (337922274598900917474426880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-519848200227 : Int)-1) * 337922274598900917474426880000 < (-159769375629526177379806767027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15130517504519777588554498047 rfl
  have hInt84 : (-159769375629526177379806767027 : Int) * 1099511627776 ≤ (-519848200227 : Int) * 337922274598900917474426880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322791757094381139885872381952 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P03AtanValue.hi))) = N3.frac (-519848200227) 1099511627776 := root129_rup_cert (-519848200227 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082P03.g.lo = N3.frac (-519848200235) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-519848200235 : Int) * 1099511627776 = (-519848200235 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P03AtanValue.lo))) = q11EdgeS002G029082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082P03.g.hi = N3.frac (-519848200227) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-519848200227 : Int) * 1099511627776 = (-519848200227 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P03AtanValue.hi))) = q11EdgeS002G029082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082P03.l.lo = N3.frac (1260274407449) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1260274407449 : Int) * 2199023255552 = (1260274407449 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.lo) = q11EdgeS002G029082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082P03.l.hi = N3.frac (39383575233) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (39383575233 : Int) * 68719476736 = (39383575233 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P03LogValue.hi) = q11EdgeS002G029082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082P03.a.lo = N3.frac (201027368777) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (201027368777 : Int) * 137438953472 = (201027368777 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G029082P03AtanValue.lo = q11EdgeS002G029082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082P03.a.hi = N3.frac (804109475109) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (804109475109 : Int) * 549755813888 = (804109475109 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G029082P03AtanValue.hi = q11EdgeS002G029082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082P03_exact : edge (q11EdgeS002G029082X - pinnedEdge 3) q11EdgeS002G029082Y = q11EdgeS002G029082P03 := by
  rw [q11EdgeS002G029082P03U_exact]
  exact q11EdgeS002G029082P03AtU_exact

end Li2Lean.P0.Q11Data
end
