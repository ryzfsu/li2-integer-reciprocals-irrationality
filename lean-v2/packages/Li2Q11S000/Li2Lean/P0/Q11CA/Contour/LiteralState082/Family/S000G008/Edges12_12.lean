/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G008.Coordinates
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
def q11EdgeS000G008082F03U : Rat := ((29532711899892601597629 : Rat) / 5000212520118395605000)
def q11EdgeS000G008082F03LogArgument : Rat := ((872186644545822469809427994587031843218421641 : Rat) / 25002125246348756772881966719283316025000000)
def q11EdgeS000G008082F03AtanArgument : Rat := ((1284030952169243547723 : Rat) / 3245582650000000000)
theorem q11EdgeS000G008082F03U_exact : q11EdgeS000G008082X + frequencyEdge 3 = q11EdgeS000G008082F03U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 2 + (7 : Int) * 5000212520118395605000) * (5000212520118395605000 : Int) = (29532711899892601597629 : Int) * 5000212520118395605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G008082X + frequencyEdge 3) = N3.frac (29532711899892601597629) (5000212520118395605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082F03U = N3.frac (29532711899892601597629) (5000212520118395605000) := rfl
  have hInt9 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29532711899892601597629 : Int) * 5000212520118395605000 = (29532711899892601597629 : Int) * 5000212520118395605000 := rfl
  have hBridge12 : (q11EdgeS000G008082X + frequencyEdge 3) = q11EdgeS000G008082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082F03LogArgument_exact : q11EdgeS000G008082F03U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082F03LogArgument := by
  have hBridge1 : q11EdgeS000G008082F03U = N3.frac (29532711899892601597629) (5000212520118395605000) := rfl
  have hInt2 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29532711899892601597629 : Int) * (29532711899892601597629 : Int) * (25002125246348756772881966719283316025000000 : Int) = (872181072162058077848525494587031843218421641 : Int) * 5000212520118395605000 * 5000212520118395605000 := rfl
  have hBridge6 : (q11EdgeS000G008082F03U * q11EdgeS000G008082F03U) = N3.frac (872181072162058077848525494587031843218421641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03U ^ 2) = (q11EdgeS000G008082F03U * q11EdgeS000G008082F03U) := pow_two q11EdgeS000G008082F03U
  have hBridge8 : (q11EdgeS000G008082F03U ^ 2) = N3.frac (872181072162058077848525494587031843218421641) (25002125246348756772881966719283316025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt10 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14929680190000000 : Int) * (14929680190000000 : Int) * (1000085009853950270915278668771332641 : Int) = (222895350575678436100000000000000 : Int) * 1000042504023679121 * 1000042504023679121 := rfl
  have hBridge14 : (q11EdgeS000G008082Y * q11EdgeS000G008082Y) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G008082Y ^ 2) = (q11EdgeS000G008082Y * q11EdgeS000G008082Y) := pow_two q11EdgeS000G008082Y
  have hBridge16 : (q11EdgeS000G008082Y ^ 2) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := hBridge15.trans hBridge14
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((872181072162058077848525494587031843218421641 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 25002125246348756772881966719283316025000000) * (25002125246348756772881966719283316025000000 : Int) = (872186644545822469809427994587031843218421641 : Int) * 25002125246348756772881966719283316025000000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082F03U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (872186644545822469809427994587031843218421641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082F03LogArgument = N3.frac (872186644545822469809427994587031843218421641) (25002125246348756772881966719283316025000000) := rfl
  have hInt23 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872186644545822469809427994587031843218421641 : Int) * 25002125246348756772881966719283316025000000 = (872186644545822469809427994587031843218421641 : Int) * 25002125246348756772881966719283316025000000 := rfl
  have hBridge26 : ((q11EdgeS000G008082F03U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082F03AtanArgument_exact : q11EdgeS000G008082F03U / q11EdgeS000G008082Y = q11EdgeS000G008082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G008082F03U = N3.frac (29532711899892601597629) (5000212520118395605000) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3245582650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29532711899892601597629 : Int) * 1000042504023679121 * (3245582650000000000 : Int) = (1284030952169243547723 : Int) * 5000212520118395605000 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082F03U / q11EdgeS000G008082Y) = N3.frac (1284030952169243547723) (3245582650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082F03AtanArgument = N3.frac (1284030952169243547723) (3245582650000000000) := rfl
  have hInt10 : (3245582650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3245582650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1284030952169243547723 : Int) * 3245582650000000000 = (1284030952169243547723 : Int) * 3245582650000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082F03U / q11EdgeS000G008082Y) = q11EdgeS000G008082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082F03LogK : Int := 5
def q11EdgeS000G008082F03LogDown : Rat := ((1198622301879 : Rat) / 1099511627776)
def q11EdgeS000G008082F03LogUp : Rat := ((149827787735 : Rat) / 137438953472)
def q11EdgeS000G008082F03LogY : Rat := ((99110674103 : Rat) / 2298133929655)
theorem q11EdgeS000G008082F03LogK_exact : logRed q11EdgeS000G008082F03LogArgument = q11EdgeS000G008082F03LogK := by
  have hBridge1 : q11EdgeS000G008082F03LogArgument = N3.frac (872186644545822469809427994587031843218421641) (25002125246348756772881966719283316025000000) := rfl
  have hInt2 : (25002125246348756772881966719283316025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7907103204343385243142956970112878576683961 : Int) * 872186644545822469809427994587031843218421641 + (-275835343752664383181802464643336827881414164 : Int) * 25002125246348756772881966719283316025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082F03LogArgument.num = (872186644545822469809427994587031843218421641 : Int) ∧ q11EdgeS000G008082F03LogArgument.den = (25002125246348756772881966719283316025000000 : Nat) := N3.canonical hInt2 (7907103204343385243142956970112878576683961) (-275835343752664383181802464643336827881414164) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872186644545822469809427994587031843218421641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872186644545822469809427994587031843218421641 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872186644545822469809427994587031843218421641 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25002125246348756772881966719283316025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25002125246348756772881966719283316025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25002125246348756772881966719283316025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800068007883160216732222935017066112800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872186644545822469809427994587031843218421641 : Int) * 1 * (800068007883160216732222935017066112800000000 : Int) = (872186644545822469809427994587031843218421641 : Int) * 25002125246348756772881966719283316025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082F03LogArgument / pow2z (5 : Int)) = N3.frac (872186644545822469809427994587031843218421641) (800068007883160216732222935017066112800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800068007883160216732222935017066112800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800068007883160216732222935017066112799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872186644545822469809427994587031843218421641 : Int) * 3 ≤ (4 : Int) * 800068007883160216732222935017066112800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583712097895173457500607756307168921544735077 rfl
  have hBridge42 : (q11EdgeS000G008082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800068007883160216732222935017066112800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800068007883160216732222935017066112799999999 rfl
  have hInt45 : (2 : Int) * 800068007883160216732222935017066112800000000 ≤ (872186644545822469809427994587031843218421641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016423917871146975963838113726963304055264923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G008082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G008082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872186644545822469809427994587031843218421641 : Int) - (Nat.log2 25002125246348756772881966719283316025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G008082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G008082F03LogDown_exact : rdn (q11EdgeS000G008082F03LogArgument / pow2z q11EdgeS000G008082F03LogK) = q11EdgeS000G008082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G008082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G008082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F03LogArgument = N3.frac (872186644545822469809427994587031843218421641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800068007883160216732222935017066112800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872186644545822469809427994587031843218421641 : Int) * 1 * (800068007883160216732222935017066112800000000 : Int) = (872186644545822469809427994587031843218421641 : Int) * 25002125246348756772881966719283316025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F03LogArgument / pow2z q11EdgeS000G008082F03LogK) = N3.frac (872186644545822469809427994587031843218421641) (800068007883160216732222935017066112800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800068007883160216732222935017066112800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198622301879 : Int) * 800068007883160216732222935017066112800000000 ≤ (872186644545822469809427994587031843218421641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405358940347205117097480563969739254215100416 rfl
  have hInt18 : (872186644545822469809427994587031843218421641 : Int) * 1099511627776 < ((1198622301879 : Int)+1) * 800068007883160216732222935017066112800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394709067535955099634742371047326858584899583 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082F03LogArgument / pow2z q11EdgeS000G008082F03LogK)) = N3.frac (1198622301879) 1099511627776 := root129_rdn_cert (1198622301879 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082F03LogDown = N3.frac (1198622301879) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198622301879 : Int) * 1099511627776 = (1198622301879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082F03LogArgument / pow2z q11EdgeS000G008082F03LogK)) = q11EdgeS000G008082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082F03LogUp_exact : rup (q11EdgeS000G008082F03LogArgument / pow2z q11EdgeS000G008082F03LogK) = q11EdgeS000G008082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G008082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G008082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F03LogArgument = N3.frac (872186644545822469809427994587031843218421641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800068007883160216732222935017066112800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872186644545822469809427994587031843218421641 : Int) * 1 * (800068007883160216732222935017066112800000000 : Int) = (872186644545822469809427994587031843218421641 : Int) * 25002125246348756772881966719283316025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F03LogArgument / pow2z q11EdgeS000G008082F03LogK) = N3.frac (872186644545822469809427994587031843218421641) (800068007883160216732222935017066112800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800068007883160216732222935017066112800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198622301880 : Int)-1) * 800068007883160216732222935017066112800000000 < (872186644545822469809427994587031843218421641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405358940347205117097480563969739254215100415 rfl
  have hInt18 : (872186644545822469809427994587031843218421641 : Int) * 1099511627776 ≤ (1198622301880 : Int) * 800068007883160216732222935017066112800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394709067535955099634742371047326858584899584 rfl
  have hBridge19 : (rup (q11EdgeS000G008082F03LogArgument / pow2z q11EdgeS000G008082F03LogK)) = N3.frac (1198622301880) 1099511627776 := root129_rup_cert (1198622301880 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082F03LogUp = N3.frac (149827787735) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198622301880 : Int) * 137438953472 = (149827787735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082F03LogArgument / pow2z q11EdgeS000G008082F03LogK)) = q11EdgeS000G008082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082F03LogY_exact : logCoordinate q11EdgeS000G008082F03LogDown = q11EdgeS000G008082F03LogY := by
  have hBridge1 : q11EdgeS000G008082F03LogDown = N3.frac (1198622301879) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1198622301879 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (99110674103 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082F03LogDown - (1 : Rat)) = N3.frac (99110674103) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1198622301879 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2298133929655 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082F03LogDown + (1 : Rat)) = N3.frac (2298133929655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99110674103 : Int) * 1099511627776 * (2298133929655 : Int) = (99110674103 : Int) * 1099511627776 * (2298133929655 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082F03LogDown - (1 : Rat)) / (q11EdgeS000G008082F03LogDown + (1 : Rat))) = N3.frac (99110674103) (2298133929655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082F03LogDown = ((q11EdgeS000G008082F03LogDown - (1 : Rat)) / (q11EdgeS000G008082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082F03LogDown = N3.frac (99110674103) (2298133929655) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt23 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99110674103 : Int) * 2298133929655 = (99110674103 : Int) * 2298133929655 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082F03LogDown = q11EdgeS000G008082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082F03LogH0 : Rat := ((407059605601875299139199331181126554085403810767402960704378731317776828778866544111004661175145446468064984081676087283231716 : Rat) / 406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875)
def q11EdgeS000G008082F03LogH1 : Rat := ((25704054815440629929649393737517533972817168894849127468935845990557372295305831085162155414273426049 : Rat) / 77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875)
def q11EdgeS000G008082F03LogH2 : Rat := ((2920751520454686677842742317718647819317111093493578864074263815313008885536 : Rat) / 14584354190291598102323431456788138317291620844014894349004096472744203421875)
def q11EdgeS000G008082F03LogH3 : Rat := ((2765446624123119763914972836909243089402592120602703 : Rat) / 19330121040126914165214616393889863780400579491783125)
def q11EdgeS000G008082F03LogH4 : Rat := ((58184021476437217046300756 : Rat) / 522860536304521716353483475)
def q11EdgeS000G008082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082F03LogP1 : Rat := ((9822925721151074854609 : Rat) / 5281419558631532488419025)
def q11EdgeS000G008082F03LogP2 : Rat := ((96489869723251363991292986607873130488542881 : Rat) / 27893392554295691436096127552510625945743981950625)
def q11EdgeS000G008082F03LogP3 : Rat := ((947812823135042168138086649079131040474402978869616501887336988529 : Rat) / 147316708992844425275994257139274124417087079232473680292970671441860640625)
def q11EdgeS000G008082F03LogP4 : Rat := ((9310294959210020254274890352090642834550578788933104766213971361006412664049206575780161 : Rat) / 778041348188038317519858015628248865805880093552411016663741621158758468238755177074105779937890625)
def q11EdgeS000G008082F03LogP5 : Rat := ((91454335826327305253977340039416445893592738546667101288825779172370008062377616928011169373078875563821612049 : Rat) / 4109162793744351820516877083549245895173701951794765802967684701399554828811351917016874283679054543792677476316599619140625)
def q11EdgeS000G008082F03LogP6 : Rat := ((898349147699218726232237508540038348664012334461462466135114878408872275829703405054821777290359116370187654856299165269714677583841 : Rat) / 21702212748482409561362983578946067179077730846108707260835669397225300289040547932089308478789711753918461176852281421597157940033044483535400390625)
theorem q11EdgeS000G008082F03LogH6_exact : hsum (q11EdgeS000G008082F03LogY ^ 2) 6 0 = q11EdgeS000G008082F03LogH6 := by
  have hBridge1 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt2 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge6 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge8 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082F03LogH5_exact : hsum (q11EdgeS000G008082F03LogY ^ 2) 5 1 = q11EdgeS000G008082F03LogH5 := by
  have hBridge1 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt2 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge6 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge8 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9822925721151074854609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5281419558631532488419025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH6)) = q11EdgeS000G008082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F03LogY ^ 2) 5 0 q11EdgeS000G008082F03LogH6 q11EdgeS000G008082F03LogH5 q11EdgeS000G008082F03LogH6_exact hBridge32
theorem q11EdgeS000G008082F03LogH4_exact : hsum (q11EdgeS000G008082F03LogY ^ 2) 4 2 = q11EdgeS000G008082F03LogH4 := by
  have hBridge1 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt2 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge6 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge8 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F03LogH4 = N3.frac (58184021476437217046300756) (522860536304521716353483475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58095615144946857372609275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9822925721151074854609 : Int) * (1 : Int) * (58095615144946857372609275 : Int) = (9822925721151074854609 : Int) * 5281419558631532488419025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH5) = N3.frac (9822925721151074854609) (58095615144946857372609275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58095615144946857372609275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522860536304521716353483475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58095615144946857372609275 + (9822925721151074854609 : Int) * 9) * (522860536304521716353483475 : Int) = (58184021476437217046300756 : Int) * 9 * 58095615144946857372609275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH5)) = N3.frac (58184021476437217046300756) (522860536304521716353483475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522860536304521716353483475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522860536304521716353483475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58184021476437217046300756 : Int) * 522860536304521716353483475 = (58184021476437217046300756 : Int) * 522860536304521716353483475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH5)) = q11EdgeS000G008082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F03LogY ^ 2) 4 1 q11EdgeS000G008082F03LogH5 q11EdgeS000G008082F03LogH4 q11EdgeS000G008082F03LogH5_exact hBridge32
theorem q11EdgeS000G008082F03LogH3_exact : hsum (q11EdgeS000G008082F03LogY ^ 2) 3 3 = q11EdgeS000G008082F03LogH3 := by
  have hBridge1 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt2 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge6 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge8 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F03LogH3 = N3.frac (2765446624123119763914972836909243089402592120602703) (19330121040126914165214616393889863780400579491783125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F03LogH4 = N3.frac (58184021476437217046300756) (522860536304521716353483475) := rfl
  have hInt19 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522860536304521716353483475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2761445862875273452173516627698551968628654213111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9822925721151074854609 : Int) * (58184021476437217046300756 : Int) * (2761445862875273452173516627698551968628654213111875 : Int) = (571537321120901677350887030098731539133986784404 : Int) * 5281419558631532488419025 * 522860536304521716353483475 := rfl
  have hBridge23 : ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH4) = N3.frac (571537321120901677350887030098731539133986784404) (2761445862875273452173516627698551968628654213111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2761445862875273452173516627698551968628654213111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19330121040126914165214616393889863780400579491783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2761445862875273452173516627698551968628654213111875 + (571537321120901677350887030098731539133986784404 : Int) * 7) * (19330121040126914165214616393889863780400579491783125 : Int) = (2765446624123119763914972836909243089402592120602703 : Int) * 7 * 2761445862875273452173516627698551968628654213111875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH4)) = N3.frac (2765446624123119763914972836909243089402592120602703) (19330121040126914165214616393889863780400579491783125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19330121040126914165214616393889863780400579491783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19330121040126914165214616393889863780400579491783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2765446624123119763914972836909243089402592120602703 : Int) * 19330121040126914165214616393889863780400579491783125 = (2765446624123119763914972836909243089402592120602703 : Int) * 19330121040126914165214616393889863780400579491783125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH4)) = q11EdgeS000G008082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F03LogY ^ 2) 3 2 q11EdgeS000G008082F03LogH4 q11EdgeS000G008082F03LogH3 q11EdgeS000G008082F03LogH4_exact hBridge32
theorem q11EdgeS000G008082F03LogH2_exact : hsum (q11EdgeS000G008082F03LogY ^ 2) 2 4 = q11EdgeS000G008082F03LogH2 := by
  have hBridge1 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt2 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge6 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge8 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F03LogH2 = N3.frac (2920751520454686677842742317718647819317111093493578864074263815313008885536) (14584354190291598102323431456788138317291620844014894349004096472744203421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F03LogH3 = N3.frac (2765446624123119763914972836909243089402592120602703) (19330121040126914165214616393889863780400579491783125) := rfl
  have hInt19 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19330121040126914165214616393889863780400579491783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14584354190291598102323431456788138317291620844014894349004096472744203421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9822925721151074854609 : Int) * (2765446624123119763914972836909243089402592120602703 : Int) * (14584354190291598102323431456788138317291620844014894349004096472744203421875 : Int) = (3880682396367057378056026361020155858786924690599994273444520764168201161 : Int) * 5281419558631532488419025 * 19330121040126914165214616393889863780400579491783125 := rfl
  have hBridge23 : ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH3) = N3.frac (3880682396367057378056026361020155858786924690599994273444520764168201161) (14584354190291598102323431456788138317291620844014894349004096472744203421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14584354190291598102323431456788138317291620844014894349004096472744203421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14584354190291598102323431456788138317291620844014894349004096472744203421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14584354190291598102323431456788138317291620844014894349004096472744203421875 + (3880682396367057378056026361020155858786924690599994273444520764168201161 : Int) * 5) * (14584354190291598102323431456788138317291620844014894349004096472744203421875 : Int) = (2920751520454686677842742317718647819317111093493578864074263815313008885536 : Int) * 5 * 14584354190291598102323431456788138317291620844014894349004096472744203421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH3)) = N3.frac (2920751520454686677842742317718647819317111093493578864074263815313008885536) (14584354190291598102323431456788138317291620844014894349004096472744203421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14584354190291598102323431456788138317291620844014894349004096472744203421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14584354190291598102323431456788138317291620844014894349004096472744203421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2920751520454686677842742317718647819317111093493578864074263815313008885536 : Int) * 14584354190291598102323431456788138317291620844014894349004096472744203421875 = (2920751520454686677842742317718647819317111093493578864074263815313008885536 : Int) * 14584354190291598102323431456788138317291620844014894349004096472744203421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH3)) = q11EdgeS000G008082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F03LogY ^ 2) 2 3 q11EdgeS000G008082F03LogH3 q11EdgeS000G008082F03LogH2 q11EdgeS000G008082F03LogH3_exact hBridge32
theorem q11EdgeS000G008082F03LogH1_exact : hsum (q11EdgeS000G008082F03LogY ^ 2) 1 5 = q11EdgeS000G008082F03LogH1 := by
  have hBridge1 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt2 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge6 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge8 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F03LogH1 = N3.frac (25704054815440629929649393737517533972817168894849127468935845990557372295305831085162155414273426049) (77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F03LogH2 = N3.frac (2920751520454686677842742317718647819317111093493578864074263815313008885536) (14584354190291598102323431456788138317291620844014894349004096472744203421875) := rfl
  have hInt19 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14584354190291598102323431456788138317291620844014894349004096472744203421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9822925721151074854609 : Int) * (2920751520454686677842742317718647819317111093493578864074263815313008885536 : Int) * (77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875 : Int) = (28690325235365451494079221785321401223125807619563919032372492318342843426910241716664676323035424 : Int) * 5281419558631532488419025 * 14584354190291598102323431456788138317291620844014894349004096472744203421875 := rfl
  have hBridge23 : ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH2) = N3.frac (28690325235365451494079221785321401223125807619563919032372492318342843426910241716664676323035424) (77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875 + (28690325235365451494079221785321401223125807619563919032372492318342843426910241716664676323035424 : Int) * 3) * (77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875 : Int) = (25704054815440629929649393737517533972817168894849127468935845990557372295305831085162155414273426049 : Int) * 3 * 77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH2)) = N3.frac (25704054815440629929649393737517533972817168894849127468935845990557372295305831085162155414273426049) (77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25704054815440629929649393737517533972817168894849127468935845990557372295305831085162155414273426049 : Int) * 77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875 = (25704054815440629929649393737517533972817168894849127468935845990557372295305831085162155414273426049 : Int) * 77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH2)) = q11EdgeS000G008082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F03LogY ^ 2) 1 4 q11EdgeS000G008082F03LogH2 q11EdgeS000G008082F03LogH1 q11EdgeS000G008082F03LogH2_exact hBridge32
theorem q11EdgeS000G008082F03LogH0_exact : hsum (q11EdgeS000G008082F03LogY ^ 2) 0 6 = q11EdgeS000G008082F03LogH0 := by
  have hBridge1 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt2 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge6 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge8 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F03LogH0 = N3.frac (407059605601875299139199331181126554085403810767402960704378731317776828778866544111004661175145446468064984081676087283231716) (406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F03LogH1 = N3.frac (25704054815440629929649393737517533972817168894849127468935845990557372295305831085162155414273426049) (77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875) := rfl
  have hInt19 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9822925721151074854609 : Int) * (25704054815440629929649393737517533972817168894849127468935845990557372295305831085162155414273426049 : Int) * (406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875 : Int) = (252489021184468908028499909751210463207317539721146210577945879220900726542704326334107090919046632589913926332724988309841 : Int) * 5281419558631532488419025 * 77026093470615793434465943547196637714782129261688690649710420494717088355636762530336472213851171875 := rfl
  have hBridge23 : ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH1) = N3.frac (252489021184468908028499909751210463207317539721146210577945879220900726542704326334107090919046632589913926332724988309841) (406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875 + (252489021184468908028499909751210463207317539721146210577945879220900726542704326334107090919046632589913926332724988309841 : Int) * 1) * (406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875 : Int) = (407059605601875299139199331181126554085403810767402960704378731317776828778866544111004661175145446468064984081676087283231716 : Int) * 1 * 406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH1)) = N3.frac (407059605601875299139199331181126554085403810767402960704378731317776828778866544111004661175145446468064984081676087283231716) (406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (407059605601875299139199331181126554085403810767402960704378731317776828778866544111004661175145446468064984081676087283231716 : Int) * 406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875 = (407059605601875299139199331181126554085403810767402960704378731317776828778866544111004661175145446468064984081676087283231716 : Int) * 406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082F03LogY ^ 2) * q11EdgeS000G008082F03LogH1)) = q11EdgeS000G008082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F03LogY ^ 2) 0 5 q11EdgeS000G008082F03LogH1 q11EdgeS000G008082F03LogH0 q11EdgeS000G008082F03LogH1_exact hBridge32
theorem q11EdgeS000G008082F03LogP0_exact : (q11EdgeS000G008082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082F03LogP0 := by
  have hBridge1 : q11EdgeS000G008082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082F03LogP1_exact : (q11EdgeS000G008082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082F03LogP1 := by
  have hBridge1 : q11EdgeS000G008082F03LogP1 = N3.frac (9822925721151074854609) (5281419558631532488419025) := rfl
  have hBridge2 : q11EdgeS000G008082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt4 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge8 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge10 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9822925721151074854609 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 1 * 5281419558631532488419025 := rfl
  have hBridge15 : (q11EdgeS000G008082F03LogP0 * (q11EdgeS000G008082F03LogY ^ 2)) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9822925721151074854609 : Int) * 5281419558631532488419025 = (9822925721151074854609 : Int) * 5281419558631532488419025 := rfl
  have hBridge19 : (q11EdgeS000G008082F03LogP0 * (q11EdgeS000G008082F03LogY ^ 2)) = q11EdgeS000G008082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F03LogY ^ 2) 0 q11EdgeS000G008082F03LogP0 q11EdgeS000G008082F03LogP1 q11EdgeS000G008082F03LogP0_exact hBridge19
theorem q11EdgeS000G008082F03LogP2_exact : (q11EdgeS000G008082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082F03LogP2 := by
  have hBridge1 : q11EdgeS000G008082F03LogP2 = N3.frac (96489869723251363991292986607873130488542881) (27893392554295691436096127552510625945743981950625) := rfl
  have hBridge2 : q11EdgeS000G008082F03LogP1 = N3.frac (9822925721151074854609) (5281419558631532488419025) := rfl
  have hBridge3 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt4 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge8 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge10 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge9.trans hBridge8
  have hInt11 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27893392554295691436096127552510625945743981950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9822925721151074854609 : Int) * (9822925721151074854609 : Int) * (27893392554295691436096127552510625945743981950625 : Int) = (96489869723251363991292986607873130488542881 : Int) * 5281419558631532488419025 * 5281419558631532488419025 := rfl
  have hBridge15 : (q11EdgeS000G008082F03LogP1 * (q11EdgeS000G008082F03LogY ^ 2)) = N3.frac (96489869723251363991292986607873130488542881) (27893392554295691436096127552510625945743981950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27893392554295691436096127552510625945743981950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27893392554295691436096127552510625945743981950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96489869723251363991292986607873130488542881 : Int) * 27893392554295691436096127552510625945743981950625 = (96489869723251363991292986607873130488542881 : Int) * 27893392554295691436096127552510625945743981950625 := rfl
  have hBridge19 : (q11EdgeS000G008082F03LogP1 * (q11EdgeS000G008082F03LogY ^ 2)) = q11EdgeS000G008082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F03LogY ^ 2) 1 q11EdgeS000G008082F03LogP1 q11EdgeS000G008082F03LogP2 q11EdgeS000G008082F03LogP1_exact hBridge19
theorem q11EdgeS000G008082F03LogP3_exact : (q11EdgeS000G008082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082F03LogP3 := by
  have hBridge1 : q11EdgeS000G008082F03LogP3 = N3.frac (947812823135042168138086649079131040474402978869616501887336988529) (147316708992844425275994257139274124417087079232473680292970671441860640625) := rfl
  have hBridge2 : q11EdgeS000G008082F03LogP2 = N3.frac (96489869723251363991292986607873130488542881) (27893392554295691436096127552510625945743981950625) := rfl
  have hBridge3 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt4 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge8 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge10 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge9.trans hBridge8
  have hInt11 : (27893392554295691436096127552510625945743981950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147316708992844425275994257139274124417087079232473680292970671441860640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96489869723251363991292986607873130488542881 : Int) * (9822925721151074854609 : Int) * (147316708992844425275994257139274124417087079232473680292970671441860640625 : Int) = (947812823135042168138086649079131040474402978869616501887336988529 : Int) * 27893392554295691436096127552510625945743981950625 * 5281419558631532488419025 := rfl
  have hBridge15 : (q11EdgeS000G008082F03LogP2 * (q11EdgeS000G008082F03LogY ^ 2)) = N3.frac (947812823135042168138086649079131040474402978869616501887336988529) (147316708992844425275994257139274124417087079232473680292970671441860640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147316708992844425275994257139274124417087079232473680292970671441860640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147316708992844425275994257139274124417087079232473680292970671441860640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (947812823135042168138086649079131040474402978869616501887336988529 : Int) * 147316708992844425275994257139274124417087079232473680292970671441860640625 = (947812823135042168138086649079131040474402978869616501887336988529 : Int) * 147316708992844425275994257139274124417087079232473680292970671441860640625 := rfl
  have hBridge19 : (q11EdgeS000G008082F03LogP2 * (q11EdgeS000G008082F03LogY ^ 2)) = q11EdgeS000G008082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F03LogY ^ 2) 2 q11EdgeS000G008082F03LogP2 q11EdgeS000G008082F03LogP3 q11EdgeS000G008082F03LogP2_exact hBridge19
theorem q11EdgeS000G008082F03LogP4_exact : (q11EdgeS000G008082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082F03LogP4 := by
  have hBridge1 : q11EdgeS000G008082F03LogP4 = N3.frac (9310294959210020254274890352090642834550578788933104766213971361006412664049206575780161) (778041348188038317519858015628248865805880093552411016663741621158758468238755177074105779937890625) := rfl
  have hBridge2 : q11EdgeS000G008082F03LogP3 = N3.frac (947812823135042168138086649079131040474402978869616501887336988529) (147316708992844425275994257139274124417087079232473680292970671441860640625) := rfl
  have hBridge3 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt4 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge8 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge10 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge9.trans hBridge8
  have hInt11 : (147316708992844425275994257139274124417087079232473680292970671441860640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (778041348188038317519858015628248865805880093552411016663741621158758468238755177074105779937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (947812823135042168138086649079131040474402978869616501887336988529 : Int) * (9822925721151074854609 : Int) * (778041348188038317519858015628248865805880093552411016663741621158758468238755177074105779937890625 : Int) = (9310294959210020254274890352090642834550578788933104766213971361006412664049206575780161 : Int) * 147316708992844425275994257139274124417087079232473680292970671441860640625 * 5281419558631532488419025 := rfl
  have hBridge15 : (q11EdgeS000G008082F03LogP3 * (q11EdgeS000G008082F03LogY ^ 2)) = N3.frac (9310294959210020254274890352090642834550578788933104766213971361006412664049206575780161) (778041348188038317519858015628248865805880093552411016663741621158758468238755177074105779937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (778041348188038317519858015628248865805880093552411016663741621158758468238755177074105779937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (778041348188038317519858015628248865805880093552411016663741621158758468238755177074105779937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9310294959210020254274890352090642834550578788933104766213971361006412664049206575780161 : Int) * 778041348188038317519858015628248865805880093552411016663741621158758468238755177074105779937890625 = (9310294959210020254274890352090642834550578788933104766213971361006412664049206575780161 : Int) * 778041348188038317519858015628248865805880093552411016663741621158758468238755177074105779937890625 := rfl
  have hBridge19 : (q11EdgeS000G008082F03LogP3 * (q11EdgeS000G008082F03LogY ^ 2)) = q11EdgeS000G008082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F03LogY ^ 2) 3 q11EdgeS000G008082F03LogP3 q11EdgeS000G008082F03LogP4 q11EdgeS000G008082F03LogP3_exact hBridge19
theorem q11EdgeS000G008082F03LogP5_exact : (q11EdgeS000G008082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082F03LogP5 := by
  have hBridge1 : q11EdgeS000G008082F03LogP5 = N3.frac (91454335826327305253977340039416445893592738546667101288825779172370008062377616928011169373078875563821612049) (4109162793744351820516877083549245895173701951794765802967684701399554828811351917016874283679054543792677476316599619140625) := rfl
  have hBridge2 : q11EdgeS000G008082F03LogP4 = N3.frac (9310294959210020254274890352090642834550578788933104766213971361006412664049206575780161) (778041348188038317519858015628248865805880093552411016663741621158758468238755177074105779937890625) := rfl
  have hBridge3 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt4 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge8 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge10 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge9.trans hBridge8
  have hInt11 : (778041348188038317519858015628248865805880093552411016663741621158758468238755177074105779937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4109162793744351820516877083549245895173701951794765802967684701399554828811351917016874283679054543792677476316599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9310294959210020254274890352090642834550578788933104766213971361006412664049206575780161 : Int) * (9822925721151074854609 : Int) * (4109162793744351820516877083549245895173701951794765802967684701399554828811351917016874283679054543792677476316599619140625 : Int) = (91454335826327305253977340039416445893592738546667101288825779172370008062377616928011169373078875563821612049 : Int) * 778041348188038317519858015628248865805880093552411016663741621158758468238755177074105779937890625 * 5281419558631532488419025 := rfl
  have hBridge15 : (q11EdgeS000G008082F03LogP4 * (q11EdgeS000G008082F03LogY ^ 2)) = N3.frac (91454335826327305253977340039416445893592738546667101288825779172370008062377616928011169373078875563821612049) (4109162793744351820516877083549245895173701951794765802967684701399554828811351917016874283679054543792677476316599619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4109162793744351820516877083549245895173701951794765802967684701399554828811351917016874283679054543792677476316599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4109162793744351820516877083549245895173701951794765802967684701399554828811351917016874283679054543792677476316599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91454335826327305253977340039416445893592738546667101288825779172370008062377616928011169373078875563821612049 : Int) * 4109162793744351820516877083549245895173701951794765802967684701399554828811351917016874283679054543792677476316599619140625 = (91454335826327305253977340039416445893592738546667101288825779172370008062377616928011169373078875563821612049 : Int) * 4109162793744351820516877083549245895173701951794765802967684701399554828811351917016874283679054543792677476316599619140625 := rfl
  have hBridge19 : (q11EdgeS000G008082F03LogP4 * (q11EdgeS000G008082F03LogY ^ 2)) = q11EdgeS000G008082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F03LogY ^ 2) 4 q11EdgeS000G008082F03LogP4 q11EdgeS000G008082F03LogP5 q11EdgeS000G008082F03LogP4_exact hBridge19
theorem q11EdgeS000G008082F03LogP6_exact : (q11EdgeS000G008082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082F03LogP6 := by
  have hBridge1 : q11EdgeS000G008082F03LogP6 = N3.frac (898349147699218726232237508540038348664012334461462466135114878408872275829703405054821777290359116370187654856299165269714677583841) (21702212748482409561362983578946067179077730846108707260835669397225300289040547932089308478789711753918461176852281421597157940033044483535400390625) := rfl
  have hBridge2 : q11EdgeS000G008082F03LogP5 = N3.frac (91454335826327305253977340039416445893592738546667101288825779172370008062377616928011169373078875563821612049) (4109162793744351820516877083549245895173701951794765802967684701399554828811351917016874283679054543792677476316599619140625) := rfl
  have hBridge3 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hInt4 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge8 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge10 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge9.trans hBridge8
  have hInt11 : (4109162793744351820516877083549245895173701951794765802967684701399554828811351917016874283679054543792677476316599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21702212748482409561362983578946067179077730846108707260835669397225300289040547932089308478789711753918461176852281421597157940033044483535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91454335826327305253977340039416445893592738546667101288825779172370008062377616928011169373078875563821612049 : Int) * (9822925721151074854609 : Int) * (21702212748482409561362983578946067179077730846108707260835669397225300289040547932089308478789711753918461176852281421597157940033044483535400390625 : Int) = (898349147699218726232237508540038348664012334461462466135114878408872275829703405054821777290359116370187654856299165269714677583841 : Int) * 4109162793744351820516877083549245895173701951794765802967684701399554828811351917016874283679054543792677476316599619140625 * 5281419558631532488419025 := rfl
  have hBridge15 : (q11EdgeS000G008082F03LogP5 * (q11EdgeS000G008082F03LogY ^ 2)) = N3.frac (898349147699218726232237508540038348664012334461462466135114878408872275829703405054821777290359116370187654856299165269714677583841) (21702212748482409561362983578946067179077730846108707260835669397225300289040547932089308478789711753918461176852281421597157940033044483535400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21702212748482409561362983578946067179077730846108707260835669397225300289040547932089308478789711753918461176852281421597157940033044483535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21702212748482409561362983578946067179077730846108707260835669397225300289040547932089308478789711753918461176852281421597157940033044483535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (898349147699218726232237508540038348664012334461462466135114878408872275829703405054821777290359116370187654856299165269714677583841 : Int) * 21702212748482409561362983578946067179077730846108707260835669397225300289040547932089308478789711753918461176852281421597157940033044483535400390625 = (898349147699218726232237508540038348664012334461462466135114878408872275829703405054821777290359116370187654856299165269714677583841 : Int) * 21702212748482409561362983578946067179077730846108707260835669397225300289040547932089308478789711753918461176852281421597157940033044483535400390625 := rfl
  have hBridge19 : (q11EdgeS000G008082F03LogP5 * (q11EdgeS000G008082F03LogY ^ 2)) = q11EdgeS000G008082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F03LogY ^ 2) 5 q11EdgeS000G008082F03LogP5 q11EdgeS000G008082F03LogP6 q11EdgeS000G008082F03LogP5_exact hBridge19
def q11EdgeS000G008082F03LogPositive : QI := ⟨((976378038509 : Rat) / 274877906944), ((1952756077019 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082F03LogPositive_exact : logPos q11EdgeS000G008082F03LogArgument q11EdgeS000G008082F03LogK = q11EdgeS000G008082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082F03LogArgument q11EdgeS000G008082F03LogK q11EdgeS000G008082F03LogDown q11EdgeS000G008082F03LogUp q11EdgeS000G008082F03LogY q11EdgeS000G008082F03LogH0 q11EdgeS000G008082F03LogP6 q11EdgeS000G008082F03LogPositive
    q11EdgeS000G008082F03LogDown_exact q11EdgeS000G008082F03LogUp_exact q11EdgeS000G008082F03LogY_exact q11EdgeS000G008082F03LogH0_exact q11EdgeS000G008082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F03LogDown = N3.frac (1198622301879) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082F03LogUp = N3.frac (149827787735) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G008082F03LogY = N3.frac (99110674103) (2298133929655) := rfl
  have hBridge7 : q11EdgeS000G008082F03LogH0 = N3.frac (407059605601875299139199331181126554085403810767402960704378731317776828778866544111004661175145446468064984081676087283231716) (406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875) := rfl
  have hBridge8 : q11EdgeS000G008082F03LogP6 = N3.frac (898349147699218726232237508540038348664012334461462466135114878408872275829703405054821777290359116370187654856299165269714677583841) (21702212748482409561362983578946067179077730846108707260835669397225300289040547932089308478789711753918461176852281421597157940033044483535400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1198622301879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198622301878 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2298133929655 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2298133929654 rfl
  have hInt15 : (0 : Int) * 2298133929655 ≤ (99110674103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99110674103 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G008082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99110674103 : Int) * (407059605601875299139199331181126554085403810767402960704378731317776828778866544111004661175145446468064984081676087283231716 : Int) * (934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125 : Int) = (40343951911303175938630821345048199966357860318122357174048995764720779007587073507115656829643777348520821034344881420736561261109450748 : Int) * 2298133929655 * 406807116580690830231170831271375343622196493227681814493800785438555928052323839784670554084226399835475070155343362294921875 := rfl
  have hBridge21 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogH0) = N3.frac (40343951911303175938630821345048199966357860318122357174048995764720779007587073507115656829643777348520821034344881420736561261109450748) (934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (40343951911303175938630821345048199966357860318122357174048995764720779007587073507115656829643777348520821034344881420736561261109450748 : Int) * (934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125 : Int) = (80687903822606351877261642690096399932715720636244714348097991529441558015174147014231313659287554697041642068689762841473122522218901496 : Int) * 1 * 934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogH0)) = N3.frac (80687903822606351877261642690096399932715720636244714348097991529441558015174147014231313659287554697041642068689762841473122522218901496) (934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21702212748482409561362983578946067179077730846108707260835669397225300289040547932089308478789711753918461176852281421597157940033044483535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49874591465878718022898258310138561289561526188068211482656307991037804506640161748806786568772510491417375528810089426867026363107825359500629647010853271484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99110674103 : Int) * (898349147699218726232237508540038348664012334461462466135114878408872275829703405054821777290359116370187654856299165269714677583841 : Int) * (49874591465878718022898258310138561289561526188068211482656307991037804506640161748806786568772510491417375528810089426867026363107825359500629647010853271484375 : Int) = (89035989608325079443318068801404420101561211925182242493884044678448211313509658105537844017772028786400720965416511865717627505807784809969623 : Int) * 2298133929655 * 21702212748482409561362983578946067179077730846108707260835669397225300289040547932089308478789711753918461176852281421597157940033044483535400390625 := rfl
  have hBridge31 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogP6) = N3.frac (89035989608325079443318068801404420101561211925182242493884044678448211313509658105537844017772028786400720965416511865717627505807784809969623) (49874591465878718022898258310138561289561526188068211482656307991037804506640161748806786568772510491417375528810089426867026363107825359500629647010853271484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2298133929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (99110674103 : Int) * (99110674103 : Int) * (5281419558631532488419025 : Int) = (9822925721151074854609 : Int) * 2298133929655 * 2298133929655 := rfl
  have hBridge36 : (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) = N3.frac (9822925721151074854609) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G008082F03LogY ^ 2) = (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogY) := pow_two q11EdgeS000G008082F03LogY
  have hBridge38 : (q11EdgeS000G008082F03LogY ^ 2) = N3.frac (9822925721151074854609) (5281419558631532488419025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5281419558631532488419025 - (9822925721151074854609 : Int) * 1) * (5281419558631532488419025 : Int) = (5271596632910381413564416 : Int) * 1 * 5281419558631532488419025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G008082F03LogY ^ 2)) = N3.frac (5271596632910381413564416) (5281419558631532488419025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49874591465878718022898258310138561289561526188068211482656307991037804506640161748806786568772510491417375528810089426867026363107825359500629647010853271484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5281419558631532488419025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49781829585875944001876343202354844100477336165603709865894981675229154382150168936006583877192902309479631367718976608007724694998279286955846087475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5271596632910381413564416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (89035989608325079443318068801404420101561211925182242493884044678448211313509658105537844017772028786400720965416511865717627505807784809969623 : Int) * 5281419558631532488419025 * (49781829585875944001876343202354844100477336165603709865894981675229154382150168936006583877192902309479631367718976608007724694998279286955846087475200000000000 : Int) = (89035989608325079443318068801404420101561211925182242493884044678448211313509658105537844017772028786400720965416511865717627505807784809969623 : Int) * 49874591465878718022898258310138561289561526188068211482656307991037804506640161748806786568772510491417375528810089426867026363107825359500629647010853271484375 * (5271596632910381413564416 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogP6) / ((1 : Rat) - (q11EdgeS000G008082F03LogY ^ 2))) = N3.frac (89035989608325079443318068801404420101561211925182242493884044678448211313509658105537844017772028786400720965416511865717627505807784809969623) (49781829585875944001876343202354844100477336165603709865894981675229154382150168936006583877192902309479631367718976608007724694998279286955846087475200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49781829585875944001876343202354844100477336165603709865894981675229154382150168936006583877192902309479631367718976608007724694998279286955846087475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24890914792937972000938171601177422050238668082801854932947490837614577191075084468003291938596451154739815683859488304003862347499139643477923043737600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (89035989608325079443318068801404420101561211925182242493884044678448211313509658105537844017772028786400720965416511865717627505807784809969623 : Int) * (24890914792937972000938171601177422050238668082801854932947490837614577191075084468003291938596451154739815683859488304003862347499139643477923043737600000000000 : Int) = (89035989608325079443318068801404420101561211925182242493884044678448211313509658105537844017772028786400720965416511865717627505807784809969623 : Int) * 1 * 49781829585875944001876343202354844100477336165603709865894981675229154382150168936006583877192902309479631367718976608007724694998279286955846087475200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogP6) / ((1 : Rat) - (q11EdgeS000G008082F03LogY ^ 2)))) = N3.frac (89035989608325079443318068801404420101561211925182242493884044678448211313509658105537844017772028786400720965416511865717627505807784809969623) (24890914792937972000938171601177422050238668082801854932947490837614577191075084468003291938596451154739815683859488304003862347499139643477923043737600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G008082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G008082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G008082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G008082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((149827787735 : Int) * 1099511627776 - (1198622301879 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G008082F03LogUp - q11EdgeS000G008082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198622301879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1198622301879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1198622301879 : Int) = (1 : Int) * 1099511627776 * (1198622301879 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G008082F03LogUp - q11EdgeS000G008082F03LogDown) / q11EdgeS000G008082F03LogDown) = N3.frac (1) (1198622301879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24890914792937972000938171601177422050238668082801854932947490837614577191075084468003291938596451154739815683859488304003862347499139643477923043737600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (821400188166953076030959662838854927657876046732461212787267197641281047305477787444108633973682888106413917567363114032127457467471608234771460443340800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((80687903822606351877261642690096399932715720636244714348097991529441558015174147014231313659287554697041642068689762841473122522218901496 : Int) * 24890914792937972000938171601177422050238668082801854932947490837614577191075084468003291938596451154739815683859488304003862347499139643477923043737600000000000 - (89035989608325079443318068801404420101561211925182242493884044678448211313509658105537844017772028786400720965416511865717627505807784809969623 : Int) * 934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125) * (821400188166953076030959662838854927657876046732461212787267197641281047305477787444108633973682888106413917567363114032127457467471608234771460443340800000000000 : Int) = (70892347017974720054737904404711785901286530973156274253446147467852358728185817439134301814816954960520028487153461373144199376379992391365962780465934163463497 : Int) * 934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125 * 24890914792937972000938171601177422050238668082801854932947490837614577191075084468003291938596451154739815683859488304003862347499139643477923043737600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogP6) / ((1 : Rat) - (q11EdgeS000G008082F03LogY ^ 2))))) = N3.frac (70892347017974720054737904404711785901286530973156274253446147467852358728185817439134301814816954960520028487153461373144199376379992391365962780465934163463497) (821400188166953076030959662838854927657876046732461212787267197641281047305477787444108633973682888106413917567363114032127457467471608234771460443340800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G008082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (821400188166953076030959662838854927657876046732461212787267197641281047305477787444108633973682888106413917567363114032127457467471608234771460443340800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1604297242513580226622968091482138530581789153774338306225131245393127045518511303601774675729849390832839682748756082093998940366155484833538008678400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((70892347017974720054737904404711785901286530973156274253446147467852358728185817439134301814816954960520028487153461373144199376379992391365962780465934163463497 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 821400188166953076030959662838854927657876046732461212787267197641281047305477787444108633973682888106413917567363114032127457467471608234771460443340800000000000) * (1604297242513580226622968091482138530581789153774338306225131245393127045518511303601774675729849390832839682748756082093998940366155484833538008678400000000000000000000 : Int) = (5698532167411396683324799082848838665968424920450678838459025127512153215370872060674548256102400837319095855349463135708483273895860831119870167896075417264298238800589 : Int) * 821400188166953076030959662838854927657876046732461212787267197641281047305477787444108633973682888106413917567363114032127457467471608234771460443340800000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogP6) / ((1 : Rat) - (q11EdgeS000G008082F03LogY ^ 2))))) + ((q11EdgeS000G008082F03LogK : Rat) * L2.lo)) = N3.frac (5698532167411396683324799082848838665968424920450678838459025127512153215370872060674548256102400837319095855349463135708483273895860831119870167896075417264298238800589) (1604297242513580226622968091482138530581789153774338306225131245393127045518511303601774675729849390832839682748756082093998940366155484833538008678400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24890914792937972000938171601177422050238668082801854932947490837614577191075084468003291938596451154739815683859488304003862347499139643477923043737600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (164280037633390615206191932567770985531575209346492242557453439528256209461095557488821726794736577621282783513472622806425491493494321646954292088668160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((80687903822606351877261642690096399932715720636244714348097991529441558015174147014231313659287554697041642068689762841473122522218901496 : Int) * 24890914792937972000938171601177422050238668082801854932947490837614577191075084468003291938596451154739815683859488304003862347499139643477923043737600000000000 + (89035989608325079443318068801404420101561211925182242493884044678448211313509658105537844017772028786400720965416511865717627505807784809969623 : Int) * 934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125) * (164280037633390615206191932567770985531575209346492242557453439528256209461095557488821726794736577621282783513472622806425491493494321646954292088668160000000000 : Int) = (14178469403594945186222643710833405832055814373169600191297226905976072664906553243343249701290877985203546732021472255118356618773955105745875632755946324291723 : Int) * 934897237439202724573785094541298778154954368663893002968619133676634037483382436378983569487149426104593568449886052486649167644970703125 * 24890914792937972000938171601177422050238668082801854932947490837614577191075084468003291938596451154739815683859488304003862347499139643477923043737600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogP6) / ((1 : Rat) - (q11EdgeS000G008082F03LogY ^ 2))))) = N3.frac (14178469403594945186222643710833405832055814373169600191297226905976072664906553243343249701290877985203546732021472255118356618773955105745875632755946324291723) (164280037633390615206191932567770985531575209346492242557453439528256209461095557488821726794736577621282783513472622806425491493494321646954292088668160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (164280037633390615206191932567770985531575209346492242557453439528256209461095557488821726794736577621282783513472622806425491493494321646954292088668160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198622301879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2079494147258109053242935855288240323184496320841673956423461259851344423558171613782553503730842754699782069790792693752221411310054704391826482135040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14178469403594945186222643710833405832055814373169600191297226905976072664906553243343249701290877985203546732021472255118356618773955105745875632755946324291723 : Int) * 1198622301879 + (1 : Int) * 164280037633390615206191932567770985531575209346492242557453439528256209461095557488821726794736577621282783513472622806425491493494321646954292088668160000000000) * (2079494147258109053242935855288240323184496320841673956423461259851344423558171613782553503730842754699782069790792693752221411310054704391826482135040000000000 : Int) = (179474296249772184438835259390349907823688299190545679700553318475530241705847973257796411106928219194514388120120587028970311107942578720538775520544130687237 : Int) * 164280037633390615206191932567770985531575209346492242557453439528256209461095557488821726794736577621282783513472622806425491493494321646954292088668160000000000 * 1198622301879 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogP6) / ((1 : Rat) - (q11EdgeS000G008082F03LogY ^ 2))))) + ((q11EdgeS000G008082F03LogUp - q11EdgeS000G008082F03LogDown) / q11EdgeS000G008082F03LogDown)) = N3.frac (179474296249772184438835259390349907823688299190545679700553318475530241705847973257796411106928219194514388120120587028970311107942578720538775520544130687237) (2079494147258109053242935855288240323184496320841673956423461259851344423558171613782553503730842754699782069790792693752221411310054704391826482135040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G008082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2079494147258109053242935855288240323184496320841673956423461259851344423558171613782553503730842754699782069790792693752221411310054704391826482135040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (20307560031817471223075545461799221906098596883219472230697863865735785386310269665845249059871511276365059275300709899924037219824752972576430489600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((179474296249772184438835259390349907823688299190545679700553318475530241705847973257796411106928219194514388120120587028970311107942578720538775520544130687237 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2079494147258109053242935855288240323184496320841673956423461259851344423558171613782553503730842754699782069790792693752221411310054704391826482135040000000000) * (20307560031817471223075545461799221906098596883219472230697863865735785386310269665845249059871511276365059275300709899924037219824752972576430489600000000000000000000 : Int) = (72133318574844748681393546143540263796604497250594618007258273804634761646544871515310284635417729164999771952360752334517765509636444009760211056177733612007754983389 : Int) * 2079494147258109053242935855288240323184496320841673956423461259851344423558171613782553503730842754699782069790792693752221411310054704391826482135040000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogP6) / ((1 : Rat) - (q11EdgeS000G008082F03LogY ^ 2))))) + ((q11EdgeS000G008082F03LogUp - q11EdgeS000G008082F03LogDown) / q11EdgeS000G008082F03LogDown)) + ((q11EdgeS000G008082F03LogK : Rat) * L2.hi)) = N3.frac (72133318574844748681393546143540263796604497250594618007258273804634761646544871515310284635417729164999771952360752334517765509636444009760211056177733612007754983389) (20307560031817471223075545461799221906098596883219472230697863865735785386310269665845249059871511276365059275300709899924037219824752972576430489600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1604297242513580226622968091482138530581789153774338306225131245393127045518511303601774675729849390832839682748756082093998940366155484833538008678400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905512154036 : Int) * 1604297242513580226622968091482138530581789153774338306225131245393127045518511303601774675729849390832839682748756082093998940366155484833538008678400000000000000000000 ≤ (5698532167411396683324799082848838665968424920450678838459025127512153215370872060674548256102400837319095855349463135708483273895860831119870167896075417264298238800589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174321675532290295175728577916001471571563392379551276854633882330141127130610678613365168918310465110014092049784474782173409041728112740253652304569353965573257560064 rfl
  have hInt114 : (5698532167411396683324799082848838665968424920450678838459025127512153215370872060674548256102400837319095855349463135708483273895860831119870167896075417264298238800589 : Int) * 1099511627776 < ((3905512154036 : Int)+1) * 1604297242513580226622968091482138530581789153774338306225131245393127045518511303601774675729849390832839682748756082093998940366155484833538008678400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429975566981289931447239513566137059010225761394787029370497363062985918387900624988409506811538925722825590698971607311825531324427372093284356373830646034426742439935 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogP6) / ((1 : Rat) - (q11EdgeS000G008082F03LogY ^ 2))))) + ((q11EdgeS000G008082F03LogK : Rat) * L2.lo))) = N3.frac (3905512154036) 1099511627776 := root129_rdn_cert (3905512154036 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (20307560031817471223075545461799221906098596883219472230697863865735785386310269665845249059871511276365059275300709899924037219824752972576430489600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905512154038 : Int)-1) * 20307560031817471223075545461799221906098596883219472230697863865735785386310269665845249059871511276365059275300709899924037219824752972576430489600000000000000000000 < (72133318574844748681393546143540263796604497250594618007258273804634761646544871515310284635417729164999771952360752334517765509636444009760211056177733612007754983389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13185816720613027854723750303364493397589497930346311773512449143758191753967901080494912531370688166098613134043122419504905565340258760993537989954701321415231012863 rfl
  have hInt118 : (72133318574844748681393546143540263796604497250594618007258273804634761646544871515310284635417729164999771952360752334517765509636444009760211056177733612007754983389 : Int) * 1099511627776 ≤ (3905512154038 : Int) * 20307560031817471223075545461799221906098596883219472230697863865735785386310269665845249059871511276365059275300709899924037219824752972576430489600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7121743311204443368351795158434728508509098952873160457185414721977593632342368585350336528500823110266446141257587480419131654484494211582892499645298678584768987136 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogP6) / ((1 : Rat) - (q11EdgeS000G008082F03LogY ^ 2))))) + ((q11EdgeS000G008082F03LogUp - q11EdgeS000G008082F03LogDown) / q11EdgeS000G008082F03LogDown)) + ((q11EdgeS000G008082F03LogK : Rat) * L2.hi))) = N3.frac (3905512154038) 1099511627776 := root129_rup_cert (3905512154038 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G008082F03LogPositive.lo = N3.frac (976378038509) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G008082F03LogPositive.hi = N3.frac (1952756077019) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905512154036 : Int) * 274877906944 = (976378038509 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogP6) / ((1 : Rat) - (q11EdgeS000G008082F03LogY ^ 2))))) + ((q11EdgeS000G008082F03LogK : Rat) * L2.lo))) = q11EdgeS000G008082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905512154038 : Int) * 549755813888 = (1952756077019 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082F03LogY * q11EdgeS000G008082F03LogP6) / ((1 : Rat) - (q11EdgeS000G008082F03LogY ^ 2))))) + ((q11EdgeS000G008082F03LogUp - q11EdgeS000G008082F03LogDown) / q11EdgeS000G008082F03LogDown)) + ((q11EdgeS000G008082F03LogK : Rat) * L2.hi))) = q11EdgeS000G008082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G008082F03LogValue : QI := ⟨((976378038509 : Rat) / 274877906944), ((1952756077019 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082F03LogValue_exact : logI q11EdgeS000G008082F03LogArgument = q11EdgeS000G008082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082F03LogArgument q11EdgeS000G008082F03LogK q11EdgeS000G008082F03LogPositive q11EdgeS000G008082F03LogValue q11EdgeS000G008082F03LogK_exact q11EdgeS000G008082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F03LogArgument = N3.frac (872186644545822469809427994587031843218421641) (25002125246348756772881966719283316025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt7 : (0 : Int) * 25002125246348756772881966719283316025000000 < (872186644545822469809427994587031843218421641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872186644545822469809427994587031843218421640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082F03LogPositive.lo = N3.frac (976378038509) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G008082F03LogPositive.hi = N3.frac (1952756077019) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G008082F03LogValue.lo = N3.frac (976378038509) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G008082F03LogValue.hi = N3.frac (1952756077019) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (976378038509 : Int) * 274877906944 = (976378038509 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G008082F03LogPositive.lo = q11EdgeS000G008082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952756077019 : Int) * 549755813888 = (1952756077019 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G008082F03LogPositive.hi = q11EdgeS000G008082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082F03AtanMagnitude : Rat := ((1284030952169243547723 : Rat) / 3245582650000000000)
def q11EdgeS000G008082F03AtanReduced : Rat := ((3245582650000000000 : Rat) / 1284030952169243547723)
def q11EdgeS000G008082F03AtanRatio : Rat := ((3245582650000000000 : Rat) / 1284030952169243547723)
def q11EdgeS000G008082F03AtanDown : Rat := ((2779182119 : Rat) / 1099511627776)
def q11EdgeS000G008082F03AtanUp : Rat := ((347397765 : Rat) / 137438953472)
def q11EdgeS000G008082F03AtanIndex : Nat := 0
theorem q11EdgeS000G008082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082F03AtanArgument = q11EdgeS000G008082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082F03AtanArgument = N3.frac (1284030952169243547723) (3245582650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3245582650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3245582649999999999 rfl
  have hInt5 : (0 : Int) * 3245582650000000000 ≤ (1284030952169243547723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1284030952169243547723 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082F03AtanMagnitude = N3.frac (1284030952169243547723) (3245582650000000000) := rfl
  have hInt8 : (3245582650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3245582650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1284030952169243547723 : Int) * 3245582650000000000 = (1284030952169243547723 : Int) * 3245582650000000000 := rfl
  have hBridge11 : q11EdgeS000G008082F03AtanArgument = q11EdgeS000G008082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082F03AtanMagnitude = q11EdgeS000G008082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G008082F03AtanMagnitude = N3.frac (1284030952169243547723) (3245582650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3245582650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3245582649999999999 rfl
  have hInt5 : (1 : Int) * 3245582650000000000 < (1284030952169243547723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280785369519243547722 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3245582650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1284030952169243547723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1284030952169243547723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3245582650000000000 * (1284030952169243547723 : Int) = (3245582650000000000 : Int) * 1 * (1284030952169243547723 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082F03AtanMagnitude) = N3.frac (3245582650000000000) (1284030952169243547723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082F03AtanReduced = N3.frac (3245582650000000000) (1284030952169243547723) := rfl
  have hInt14 : (1284030952169243547723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1284030952169243547723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3245582650000000000 : Int) * 1284030952169243547723 = (3245582650000000000 : Int) * 1284030952169243547723 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082F03AtanMagnitude) = q11EdgeS000G008082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082F03AtanIndex_exact : atIdx q11EdgeS000G008082F03AtanReduced = q11EdgeS000G008082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G008082F03AtanReduced = N3.frac (3245582650000000000) (1284030952169243547723) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1284030952169243547723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1284030952169243547722 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3245582650000000000 : Int) * 8 < (1 : Int) * 1284030952169243547723 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258066290969243547722 rfl
  have hBridge13 : q11EdgeS000G008082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082F03AtanIndex]
theorem q11EdgeS000G008082F03AtanRatio_exact : (q11EdgeS000G008082F03AtanReduced - (q11EdgeS000G008082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082F03AtanReduced * ((q11EdgeS000G008082F03AtanIndex : Rat) / 4)) = q11EdgeS000G008082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G008082F03AtanReduced = N3.frac (3245582650000000000) (1284030952169243547723) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1284030952169243547723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1284030952169243547723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3245582650000000000 : Int) * 1 - (0 : Int) * 1284030952169243547723) * (1284030952169243547723 : Int) = (3245582650000000000 : Int) * 1284030952169243547723 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082F03AtanReduced - ((q11EdgeS000G008082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3245582650000000000) (1284030952169243547723) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1284030952169243547723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3245582650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1284030952169243547723 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082F03AtanReduced * ((q11EdgeS000G008082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082F03AtanReduced * ((q11EdgeS000G008082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1284030952169243547723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1284030952169243547723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3245582650000000000 : Int) * 1 * (1284030952169243547723 : Int) = (3245582650000000000 : Int) * 1284030952169243547723 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082F03AtanReduced - ((q11EdgeS000G008082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082F03AtanReduced * ((q11EdgeS000G008082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3245582650000000000) (1284030952169243547723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082F03AtanRatio = N3.frac (3245582650000000000) (1284030952169243547723) := rfl
  have hInt35 : (1284030952169243547723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1284030952169243547723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3245582650000000000 : Int) * 1284030952169243547723 = (3245582650000000000 : Int) * 1284030952169243547723 := rfl
  have hBridge38 : ((q11EdgeS000G008082F03AtanReduced - ((q11EdgeS000G008082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082F03AtanReduced * ((q11EdgeS000G008082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082F03AtanDown_exact : rdn q11EdgeS000G008082F03AtanRatio = q11EdgeS000G008082F03AtanDown := by
  have hBridge1 : q11EdgeS000G008082F03AtanRatio = N3.frac (3245582650000000000) (1284030952169243547723) := rfl
  have hInt2 : 0 < (1284030952169243547723 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2779182119 : Int) * 1284030952169243547723 ≤ (3245582650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71737756812115234963 rfl
  have hInt4 : (3245582650000000000 : Int) * 1099511627776 < ((2779182119 : Int)+1) * 1284030952169243547723 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212293195357128312759 rfl
  have hBridge5 : (rdn q11EdgeS000G008082F03AtanRatio) = N3.frac (2779182119) 1099511627776 := root129_rdn_cert (2779182119 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2779182119 : Int) * 1099511627776 = (2779182119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082F03AtanRatio) = q11EdgeS000G008082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082F03AtanUp_exact : rup q11EdgeS000G008082F03AtanRatio = q11EdgeS000G008082F03AtanUp := by
  have hBridge1 : q11EdgeS000G008082F03AtanRatio = N3.frac (3245582650000000000) (1284030952169243547723) := rfl
  have hInt2 : 0 < (1284030952169243547723 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2779182120 : Int)-1) * 1284030952169243547723 < (3245582650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71737756812115234962 rfl
  have hInt4 : (3245582650000000000 : Int) * 1099511627776 ≤ (2779182120 : Int) * 1284030952169243547723 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1212293195357128312760 rfl
  have hBridge5 : (rup q11EdgeS000G008082F03AtanRatio) = N3.frac (2779182120) 1099511627776 := root129_rup_cert (2779182120 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082F03AtanUp = N3.frac (347397765) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2779182120 : Int) * 137438953472 = (347397765 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082F03AtanRatio) = q11EdgeS000G008082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082F03AtanH0 : Rat := ((1278210967485137193677976781529170961956658446923385348902878260852531917983365754022178909450647834612357590305078825471459 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G008082F03AtanH1 : Rat := ((352436509893238710651165806648304187082238154522348483170117654505355354338049231618030728759499501 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G008082F03AtanH2 : Rat := ((174917061164174559398914437243760319800282590830757273764569924794481573699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G008082F03AtanH3 : Rat := ((144687943106964979542770895088423104563015599143775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G008082F03AtanH4 : Rat := ((13298114501081665797796487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G008082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082F03AtanP1 : Rat := ((7723853250569330161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G008082F03AtanP2 : Rat := ((59657909036330407729049883332224285921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G008082F03AtanP3 : Rat := ((460788934632430034768424406669296994994411562441512963281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G008082F03AtanP4 : Rat := ((3559066110587073317785007718347913935168179810318442365300170641718358818241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G008082F03AtanP5 : Rat := ((27489704347249109335312196923169962286542295419235927971646958489696498307713893675894918266801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G008082F03AtanP6 : Rat := ((212326442279689879501018187294646209568819198995286587964914421552339556279754681961382389741949406589169654284961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G008082F03AtanH6_exact : hsum (-q11EdgeS000G008082F03AtanDown ^ 2) 6 0 = q11EdgeS000G008082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2779182119 : Int) * (2779182119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03AtanDown ^ 2) = (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) := pow_two q11EdgeS000G008082F03AtanDown
  have hBridge8 : (q11EdgeS000G008082F03AtanDown ^ 2) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F03AtanDown ^ 2)) = N3.frac (-7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082F03AtanH5_exact : hsum (-q11EdgeS000G008082F03AtanDown ^ 2) 5 1 = q11EdgeS000G008082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2779182119 : Int) * (2779182119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03AtanDown ^ 2) = (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) := pow_two q11EdgeS000G008082F03AtanDown
  have hBridge8 : (q11EdgeS000G008082F03AtanDown ^ 2) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F03AtanDown ^ 2)) = N3.frac (-7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7723853250569330161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH6)) = q11EdgeS000G008082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F03AtanDown ^ 2) 5 0 q11EdgeS000G008082F03AtanH6 q11EdgeS000G008082F03AtanH5 q11EdgeS000G008082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3c89792af062851c : q11EdgeS000G008082F03AtanH4 = N3.frac (13298114501081665797796487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanH4_exact : hsum (-q11EdgeS000G008082F03AtanDown ^ 2) 4 2 = q11EdgeS000G008082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2779182119 : Int) * (2779182119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03AtanDown ^ 2) = (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) := pow_two q11EdgeS000G008082F03AtanDown
  have hBridge8 : (q11EdgeS000G008082F03AtanDown ^ 2) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F03AtanDown ^ 2)) = N3.frac (-7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F03AtanH4 = N3.frac (13298114501081665797796487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c89792af062851c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7723853250569330161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7723853250569330161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH5) = N3.frac (-7723853250569330161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7723853250569330161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298114501081665797796487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH5)) = N3.frac (13298114501081665797796487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298114501081665797796487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298114501081665797796487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH5)) = q11EdgeS000G008082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F03AtanDown ^ 2) 4 1 q11EdgeS000G008082F03AtanH5 q11EdgeS000G008082F03AtanH4 q11EdgeS000G008082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_62fa64d08d2cc1a8 : q11EdgeS000G008082F03AtanH3 = N3.frac (144687943106964979542770895088423104563015599143775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanH3_exact : hsum (-q11EdgeS000G008082F03AtanDown ^ 2) 3 3 = q11EdgeS000G008082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2779182119 : Int) * (2779182119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03AtanDown ^ 2) = (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) := pow_two q11EdgeS000G008082F03AtanDown
  have hBridge8 : (q11EdgeS000G008082F03AtanDown ^ 2) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F03AtanDown ^ 2)) = N3.frac (-7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F03AtanH3 = N3.frac (144687943106964979542770895088423104563015599143775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62fa64d08d2cc1a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F03AtanH4 = N3.frac (13298114501081665797796487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c89792af062851c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7723853250569330161 : Int) * (13298114501081665797796487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-102712684915622770557621498416340417388944407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH4) = N3.frac (-102712684915622770557621498416340417388944407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-102712684915622770557621498416340417388944407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687943106964979542770895088423104563015599143775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH4)) = N3.frac (144687943106964979542770895088423104563015599143775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687943106964979542770895088423104563015599143775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687943106964979542770895088423104563015599143775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH4)) = q11EdgeS000G008082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F03AtanDown ^ 2) 3 2 q11EdgeS000G008082F03AtanH4 q11EdgeS000G008082F03AtanH3 q11EdgeS000G008082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6f39a846a2b8cc8f : q11EdgeS000G008082F03AtanH2 = N3.frac (174917061164174559398914437243760319800282590830757273764569924794481573699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanH2_exact : hsum (-q11EdgeS000G008082F03AtanDown ^ 2) 2 4 = q11EdgeS000G008082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2779182119 : Int) * (2779182119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03AtanDown ^ 2) = (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) := pow_two q11EdgeS000G008082F03AtanDown
  have hBridge8 : (q11EdgeS000G008082F03AtanDown ^ 2) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F03AtanDown ^ 2)) = N3.frac (-7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F03AtanH2 = N3.frac (174917061164174559398914437243760319800282590830757273764569924794481573699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f39a846a2b8cc8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F03AtanH3 = N3.frac (144687943106964979542770895088423104563015599143775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62fa64d08d2cc1a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7723853250569330161 : Int) * (144687943106964979542770895088423104563015599143775 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-159649777097845966403065957722653327662991985800617893817826697556825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH3) = N3.frac (-159649777097845966403065957722653327662991985800617893817826697556825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-159649777097845966403065957722653327662991985800617893817826697556825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174917061164174559398914437243760319800282590830757273764569924794481573699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH3)) = N3.frac (174917061164174559398914437243760319800282590830757273764569924794481573699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174917061164174559398914437243760319800282590830757273764569924794481573699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174917061164174559398914437243760319800282590830757273764569924794481573699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH3)) = q11EdgeS000G008082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F03AtanDown ^ 2) 2 3 q11EdgeS000G008082F03AtanH3 q11EdgeS000G008082F03AtanH2 q11EdgeS000G008082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3831773a54a8b998 : q11EdgeS000G008082F03AtanH1 = N3.frac (352436509893238710651165806648304187082238154522348483170117654505355354338049231618030728759499501) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanH1_exact : hsum (-q11EdgeS000G008082F03AtanDown ^ 2) 1 5 = q11EdgeS000G008082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2779182119 : Int) * (2779182119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03AtanDown ^ 2) = (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) := pow_two q11EdgeS000G008082F03AtanDown
  have hBridge8 : (q11EdgeS000G008082F03AtanDown ^ 2) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F03AtanDown ^ 2)) = N3.frac (-7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F03AtanH1 = N3.frac (352436509893238710651165806648304187082238154522348483170117654505355354338049231618030728759499501) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3831773a54a8b998
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F03AtanH2 = N3.frac (174917061164174559398914437243760319800282590830757273764569924794481573699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f39a846a2b8cc8f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-7723853250569330161 : Int) * (174917061164174559398914437243760319800282590830757273764569924794481573699 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1351033711452944012774869671911827208091666499223871144210785310900415756459135758015585035539 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH2) = N3.frac (-1351033711452944012774869671911827208091666499223871144210785310900415756459135758015585035539) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1351033711452944012774869671911827208091666499223871144210785310900415756459135758015585035539 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352436509893238710651165806648304187082238154522348483170117654505355354338049231618030728759499501 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH2)) = N3.frac (352436509893238710651165806648304187082238154522348483170117654505355354338049231618030728759499501) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352436509893238710651165806648304187082238154522348483170117654505355354338049231618030728759499501 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352436509893238710651165806648304187082238154522348483170117654505355354338049231618030728759499501 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH2)) = q11EdgeS000G008082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F03AtanDown ^ 2) 1 4 q11EdgeS000G008082F03AtanH2 q11EdgeS000G008082F03AtanH1 q11EdgeS000G008082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b07ba7566638b753 : q11EdgeS000G008082F03AtanH0 = N3.frac (1278210967485137193677976781529170961956658446923385348902878260852531917983365754022178909450647834612357590305078825471459) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanH0_exact : hsum (-q11EdgeS000G008082F03AtanDown ^ 2) 0 6 = q11EdgeS000G008082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2779182119 : Int) * (2779182119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F03AtanDown ^ 2) = (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) := pow_two q11EdgeS000G008082F03AtanDown
  have hBridge8 : (q11EdgeS000G008082F03AtanDown ^ 2) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F03AtanDown ^ 2)) = N3.frac (-7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F03AtanH0 = N3.frac (1278210967485137193677976781529170961956658446923385348902878260852531917983365754022178909450647834612357590305078825471459) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b07ba7566638b753
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F03AtanH1 = N3.frac (352436509893238710651165806648304187082238154522348483170117654505355354338049231618030728759499501) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3831773a54a8b998
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-7723853250569330161 : Int) * (352436509893238710651165806648304187082238154522348483170117654505355354338049231618030728759499501 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2722167882558201703208612319915836545920527080289948298120635088654914970637319495540423020391948414479821431183749661 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH1) = N3.frac (-2722167882558201703208612319915836545920527080289948298120635088654914970637319495540423020391948414479821431183749661) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2722167882558201703208612319915836545920527080289948298120635088654914970637319495540423020391948414479821431183749661 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278210967485137193677976781529170961956658446923385348902878260852531917983365754022178909450647834612357590305078825471459 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH1)) = N3.frac (1278210967485137193677976781529170961956658446923385348902878260852531917983365754022178909450647834612357590305078825471459) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278210967485137193677976781529170961956658446923385348902878260852531917983365754022178909450647834612357590305078825471459 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278210967485137193677976781529170961956658446923385348902878260852531917983365754022178909450647834612357590305078825471459 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082F03AtanDown ^ 2)) * q11EdgeS000G008082F03AtanH1)) = q11EdgeS000G008082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F03AtanDown ^ 2) 0 5 q11EdgeS000G008082F03AtanH1 q11EdgeS000G008082F03AtanH0 q11EdgeS000G008082F03AtanH1_exact hBridge33
theorem q11EdgeS000G008082F03AtanP0_exact : (q11EdgeS000G008082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G008082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_79952c3a1081fe27 : q11EdgeS000G008082F03AtanP1 = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanP1_exact : (q11EdgeS000G008082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G008082F03AtanP1 = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_79952c3a1081fe27
  have hBridge2 : q11EdgeS000G008082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2779182119 : Int) * (2779182119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F03AtanDown ^ 2) = (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) := pow_two q11EdgeS000G008082F03AtanDown
  have hBridge10 : (q11EdgeS000G008082F03AtanDown ^ 2) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7723853250569330161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F03AtanP0 * (q11EdgeS000G008082F03AtanDown ^ 2)) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7723853250569330161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7723853250569330161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F03AtanP0 * (q11EdgeS000G008082F03AtanDown ^ 2)) = q11EdgeS000G008082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F03AtanDown ^ 2) 0 q11EdgeS000G008082F03AtanP0 q11EdgeS000G008082F03AtanP1 q11EdgeS000G008082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b1f39cf36bfe9f0e : q11EdgeS000G008082F03AtanP2 = N3.frac (59657909036330407729049883332224285921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanP2_exact : (q11EdgeS000G008082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G008082F03AtanP2 = N3.frac (59657909036330407729049883332224285921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b1f39cf36bfe9f0e
  have hBridge2 : q11EdgeS000G008082F03AtanP1 = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_79952c3a1081fe27
  have hBridge3 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2779182119 : Int) * (2779182119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F03AtanDown ^ 2) = (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) := pow_two q11EdgeS000G008082F03AtanDown
  have hBridge10 : (q11EdgeS000G008082F03AtanDown ^ 2) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7723853250569330161 : Int) * (7723853250569330161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (59657909036330407729049883332224285921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F03AtanP1 * (q11EdgeS000G008082F03AtanDown ^ 2)) = N3.frac (59657909036330407729049883332224285921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59657909036330407729049883332224285921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (59657909036330407729049883332224285921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F03AtanP1 * (q11EdgeS000G008082F03AtanDown ^ 2)) = q11EdgeS000G008082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F03AtanDown ^ 2) 1 q11EdgeS000G008082F03AtanP1 q11EdgeS000G008082F03AtanP2 q11EdgeS000G008082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_132082d5d3ede5e6 : q11EdgeS000G008082F03AtanP3 = N3.frac (460788934632430034768424406669296994994411562441512963281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanP3_exact : (q11EdgeS000G008082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G008082F03AtanP3 = N3.frac (460788934632430034768424406669296994994411562441512963281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_132082d5d3ede5e6
  have hBridge2 : q11EdgeS000G008082F03AtanP2 = N3.frac (59657909036330407729049883332224285921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b1f39cf36bfe9f0e
  have hBridge3 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2779182119 : Int) * (2779182119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F03AtanDown ^ 2) = (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) := pow_two q11EdgeS000G008082F03AtanDown
  have hBridge10 : (q11EdgeS000G008082F03AtanDown ^ 2) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59657909036330407729049883332224285921 : Int) * (7723853250569330161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (460788934632430034768424406669296994994411562441512963281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F03AtanP2 * (q11EdgeS000G008082F03AtanDown ^ 2)) = N3.frac (460788934632430034768424406669296994994411562441512963281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (460788934632430034768424406669296994994411562441512963281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (460788934632430034768424406669296994994411562441512963281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F03AtanP2 * (q11EdgeS000G008082F03AtanDown ^ 2)) = q11EdgeS000G008082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F03AtanDown ^ 2) 2 q11EdgeS000G008082F03AtanP2 q11EdgeS000G008082F03AtanP3 q11EdgeS000G008082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e2b097d4b3bb6a68 : q11EdgeS000G008082F03AtanP4 = N3.frac (3559066110587073317785007718347913935168179810318442365300170641718358818241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanP4_exact : (q11EdgeS000G008082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G008082F03AtanP4 = N3.frac (3559066110587073317785007718347913935168179810318442365300170641718358818241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2b097d4b3bb6a68
  have hBridge2 : q11EdgeS000G008082F03AtanP3 = N3.frac (460788934632430034768424406669296994994411562441512963281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_132082d5d3ede5e6
  have hBridge3 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2779182119 : Int) * (2779182119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F03AtanDown ^ 2) = (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) := pow_two q11EdgeS000G008082F03AtanDown
  have hBridge10 : (q11EdgeS000G008082F03AtanDown ^ 2) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (460788934632430034768424406669296994994411562441512963281 : Int) * (7723853250569330161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3559066110587073317785007718347913935168179810318442365300170641718358818241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F03AtanP3 * (q11EdgeS000G008082F03AtanDown ^ 2)) = N3.frac (3559066110587073317785007718347913935168179810318442365300170641718358818241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3559066110587073317785007718347913935168179810318442365300170641718358818241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3559066110587073317785007718347913935168179810318442365300170641718358818241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F03AtanP3 * (q11EdgeS000G008082F03AtanDown ^ 2)) = q11EdgeS000G008082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F03AtanDown ^ 2) 3 q11EdgeS000G008082F03AtanP3 q11EdgeS000G008082F03AtanP4 q11EdgeS000G008082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e5cd32bfb37d59ce : q11EdgeS000G008082F03AtanP5 = N3.frac (27489704347249109335312196923169962286542295419235927971646958489696498307713893675894918266801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanP5_exact : (q11EdgeS000G008082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G008082F03AtanP5 = N3.frac (27489704347249109335312196923169962286542295419235927971646958489696498307713893675894918266801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5cd32bfb37d59ce
  have hBridge2 : q11EdgeS000G008082F03AtanP4 = N3.frac (3559066110587073317785007718347913935168179810318442365300170641718358818241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2b097d4b3bb6a68
  have hBridge3 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2779182119 : Int) * (2779182119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F03AtanDown ^ 2) = (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) := pow_two q11EdgeS000G008082F03AtanDown
  have hBridge10 : (q11EdgeS000G008082F03AtanDown ^ 2) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3559066110587073317785007718347913935168179810318442365300170641718358818241 : Int) * (7723853250569330161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (27489704347249109335312196923169962286542295419235927971646958489696498307713893675894918266801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F03AtanP4 * (q11EdgeS000G008082F03AtanDown ^ 2)) = N3.frac (27489704347249109335312196923169962286542295419235927971646958489696498307713893675894918266801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27489704347249109335312196923169962286542295419235927971646958489696498307713893675894918266801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (27489704347249109335312196923169962286542295419235927971646958489696498307713893675894918266801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F03AtanP4 * (q11EdgeS000G008082F03AtanDown ^ 2)) = q11EdgeS000G008082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F03AtanDown ^ 2) 4 q11EdgeS000G008082F03AtanP4 q11EdgeS000G008082F03AtanP5 q11EdgeS000G008082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a44ce96c8c01e105 : q11EdgeS000G008082F03AtanP6 = N3.frac (212326442279689879501018187294646209568819198995286587964914421552339556279754681961382389741949406589169654284961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanP6_exact : (q11EdgeS000G008082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G008082F03AtanP6 = N3.frac (212326442279689879501018187294646209568819198995286587964914421552339556279754681961382389741949406589169654284961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a44ce96c8c01e105
  have hBridge2 : q11EdgeS000G008082F03AtanP5 = N3.frac (27489704347249109335312196923169962286542295419235927971646958489696498307713893675894918266801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5cd32bfb37d59ce
  have hBridge3 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2779182119 : Int) * (2779182119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723853250569330161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F03AtanDown ^ 2) = (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanDown) := pow_two q11EdgeS000G008082F03AtanDown
  have hBridge10 : (q11EdgeS000G008082F03AtanDown ^ 2) = N3.frac (7723853250569330161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27489704347249109335312196923169962286542295419235927971646958489696498307713893675894918266801 : Int) * (7723853250569330161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (212326442279689879501018187294646209568819198995286587964914421552339556279754681961382389741949406589169654284961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F03AtanP5 * (q11EdgeS000G008082F03AtanDown ^ 2)) = N3.frac (212326442279689879501018187294646209568819198995286587964914421552339556279754681961382389741949406589169654284961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212326442279689879501018187294646209568819198995286587964914421552339556279754681961382389741949406589169654284961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (212326442279689879501018187294646209568819198995286587964914421552339556279754681961382389741949406589169654284961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F03AtanP5 * (q11EdgeS000G008082F03AtanDown ^ 2)) = q11EdgeS000G008082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F03AtanDown ^ 2) 5 q11EdgeS000G008082F03AtanP5 q11EdgeS000G008082F03AtanP6 q11EdgeS000G008082F03AtanP5_exact hBridge19
def q11EdgeS000G008082F03AtanSeries : QI := ⟨((55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143 : Rat) / (6435 * 2 ^ 520)), ((55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G008082F03AtanShifted : QI := ⟨((55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143 : Rat) / (6435 * 2 ^ 520)), ((55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G008082F03AtanPositive : QI := ⟨((660688653374050339975505222277737513438492688646966563254480444535151458970335068009400349036032605910946973670797484105183886391784750387241102947559353667483186536327218651 : Rat) / (122737884521484375 * 2 ^ 520)), ((660688653374433496790685444643427598776253682816896582960831069927871240177418776042507547080104492117900966587878262454577573400060917328987620964593499271145768641584888357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G008082F03AtanValue : QI := ⟨((1724329649977 : Rat) / 1099511627776), ((1724329649979 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f13f939d0d35f061 : q11EdgeS000G008082F03AtanSeries.lo = N3.frac (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3968c2feff89cbe1 : q11EdgeS000G008082F03AtanSeries.hi = N3.frac (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanSeries_exact : atser q11EdgeS000G008082F03AtanRatio = q11EdgeS000G008082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082F03AtanRatio q11EdgeS000G008082F03AtanDown q11EdgeS000G008082F03AtanUp q11EdgeS000G008082F03AtanH0 q11EdgeS000G008082F03AtanP6 q11EdgeS000G008082F03AtanSeries
    q11EdgeS000G008082F03AtanDown_exact q11EdgeS000G008082F03AtanUp_exact q11EdgeS000G008082F03AtanH0_exact q11EdgeS000G008082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F03AtanDown = N3.frac (2779182119) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082F03AtanUp = N3.frac (347397765) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G008082F03AtanH0 = N3.frac (1278210967485137193677976781529170961956658446923385348902878260852531917983365754022178909450647834612357590305078825471459) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b07ba7566638b753
  have hBridge7 : q11EdgeS000G008082F03AtanP6 = N3.frac (212326442279689879501018187294646209568819198995286587964914421552339556279754681961382389741949406589169654284961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a44ce96c8c01e105
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2779182119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2779182119 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (2779182119 : Int) * (1278210967485137193677976781529170961956658446923385348902878260852531917983365754022178909450647834612357590305078825471459 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (3552381065144383686931672915323041414363974408679783124617455530195174402336144643015391954564160574920733511409802826635800597641621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanH0) = N3.frac (3552381065144383686931672915323041414363974408679783124617455530195174402336144643015391954564160574920733511409802826635800597641621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2779182119 : Int) * (212326442279689879501018187294646209568819198995286587964914421552339556279754681961382389741949406589169654284961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (590093851774599709974494388423073730064789017791603250552610759743490317429088373813605786092314814995281082246175341812359 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanP6) = N3.frac (590093851774599709974494388423073730064789017791603250552610759743490317429088373813605786092314814995281082246175341812359) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (590093851774599709974494388423073730064789017791603250552610759743490317429088373813605786092314814995281082246175341812359 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (590093851774599709974494388423073730064789017791603250552610759743490317429088373813605786092314814995281082246175341812359 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanP6) / (13 : Rat)) = N3.frac (590093851774599709974494388423073730064789017791603250552610759743490317429088373813605786092314814995281082246175341812359) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((3552381065144383686931672915323041414363974408679783124617455530195174402336144643015391954564160574920733511409802826635800597641621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (590093851774599709974494388423073730064789017791603250552610759743490317429088373813605786092314814995281082246175341812359 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanH0) - ((q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanP6) / (13 : Rat))) = N3.frac (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((3552381065144383686931672915323041414363974408679783124617455530195174402336144643015391954564160574920733511409802826635800597641621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (590093851774599709974494388423073730064789017791603250552610759743490317429088373813605786092314814995281082246175341812359 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (55829347479921124775713466425426380652573989290546965629359781589767091567161405046190917573261083546492078113400530936226676709640673564773505675980100684553 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanH0) + ((q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanP6) / (13 : Rat))) = N3.frac (55829347479921124775713466425426380652573989290546965629359781589767091567161405046190917573261083546492078113400530936226676709640673564773505675980100684553) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((347397765 : Int) * 1099511627776 - (2779182119 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G008082F03AtanUp - q11EdgeS000G008082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((55829347479921124775713466425426380652573989290546965629359781589767091567161405046190917573261083546492078113400530936226676709640673564773505675980100684553 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanH0) + ((q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G008082F03AtanUp - q11EdgeS000G008082F03AtanDown)) = N3.frac (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082F03AtanSeries.lo = N3.frac (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f13f939d0d35f061
  have hBridge52 : q11EdgeS000G008082F03AtanSeries.hi = N3.frac (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3968c2feff89cbe1
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanH0) - ((q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanP6) / (13 : Rat))) = q11EdgeS000G008082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanH0) + ((q11EdgeS000G008082F03AtanDown * q11EdgeS000G008082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G008082F03AtanUp - q11EdgeS000G008082F03AtanDown)) = q11EdgeS000G008082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_38b1fc4f773ea1a4 : q11EdgeS000G008082F03AtanShifted.lo = N3.frac (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d493155b53126a1 : q11EdgeS000G008082F03AtanShifted.hi = N3.frac (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanShifted_exact : atanS q11EdgeS000G008082F03AtanReduced = q11EdgeS000G008082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082F03AtanReduced q11EdgeS000G008082F03AtanRatio q11EdgeS000G008082F03AtanIndex q11EdgeS000G008082F03AtanSeries q11EdgeS000G008082F03AtanShifted
    q11EdgeS000G008082F03AtanIndex_exact q11EdgeS000G008082F03AtanRatio_exact q11EdgeS000G008082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F03AtanSeries.lo = N3.frac (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f13f939d0d35f061
  have hBridge5 : q11EdgeS000G008082F03AtanSeries.hi = N3.frac (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3968c2feff89cbe1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082F03AtanSeries.lo) = N3.frac (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082F03AtanSeries.hi) = N3.frac (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082F03AtanShifted.lo = N3.frac (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38b1fc4f773ea1a4
  have hBridge17 : q11EdgeS000G008082F03AtanShifted.hi = N3.frac (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d493155b53126a1
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082F03AtanSeries.lo) = q11EdgeS000G008082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082F03AtanSeries.hi) = q11EdgeS000G008082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4a971f4354176efa : q11EdgeS000G008082F03AtanPositive.lo = N3.frac (660688653374050339975505222277737513438492688646966563254480444535151458970335068009400349036032605910946973670797484105183886391784750387241102947559353667483186536327218651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_194d539d129174dd : q11EdgeS000G008082F03AtanPositive.hi = N3.frac (660688653374433496790685444643427598776253682816896582960831069927871240177418776042507547080104492117900966587878262454577573400060917328987620964593499271145768641584888357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F03AtanPositive_exact : atanP q11EdgeS000G008082F03AtanMagnitude = q11EdgeS000G008082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082F03AtanMagnitude q11EdgeS000G008082F03AtanReduced q11EdgeS000G008082F03AtanShifted q11EdgeS000G008082F03AtanPositive
    q11EdgeS000G008082F03AtanReduced_exact q11EdgeS000G008082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F03AtanMagnitude = N3.frac (1284030952169243547723) (3245582650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3245582650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3245582649999999999 rfl
  have hInt7 : (1 : Int) * 3245582650000000000 < (1284030952169243547723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280785369519243547722 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082F03AtanShifted.lo = N3.frac (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38b1fc4f773ea1a4
  have hBridge24 : q11EdgeS000G008082F03AtanShifted.hi = N3.frac (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d493155b53126a1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (55829347500009576696996876434366958826293014468039194677408870945545766602350672185496109338735253319705648947814017237992928327972881288269725791926077967113 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (660688653374050339975505222277737513438492688646966563254480444535151458970335068009400349036032605910946973670797484105183886391784750387241102947559353667483186536327218651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082F03AtanShifted.hi) = N3.frac (660688653374050339975505222277737513438492688646966563254480444535151458970335068009400349036032605910946973670797484105183886391784750387241102947559353667483186536327218651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (55829347479921124775713466425425796459660732436834090879915242746774327426033791358972870488608937491077823315910455466498445317973828236502081962391706449143 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (660688653374433496790685444643427598776253682816896582960831069927871240177418776042507547080104492117900966587878262454577573400060917328987620964593499271145768641584888357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082F03AtanShifted.lo) = N3.frac (660688653374433496790685444643427598776253682816896582960831069927871240177418776042507547080104492117900966587878262454577573400060917328987620964593499271145768641584888357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082F03AtanPositive.lo = N3.frac (660688653374050339975505222277737513438492688646966563254480444535151458970335068009400349036032605910946973670797484105183886391784750387241102947559353667483186536327218651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a971f4354176efa
  have hBridge46 : q11EdgeS000G008082F03AtanPositive.hi = N3.frac (660688653374433496790685444643427598776253682816896582960831069927871240177418776042507547080104492117900966587878262454577573400060917328987620964593499271145768641584888357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_194d539d129174dd
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (660688653374050339975505222277737513438492688646966563254480444535151458970335068009400349036032605910946973670797484105183886391784750387241102947559353667483186536327218651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (660688653374050339975505222277737513438492688646966563254480444535151458970335068009400349036032605910946973670797484105183886391784750387241102947559353667483186536327218651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082F03AtanShifted.hi) = q11EdgeS000G008082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (660688653374433496790685444643427598776253682816896582960831069927871240177418776042507547080104492117900966587878262454577573400060917328987620964593499271145768641584888357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (660688653374433496790685444643427598776253682816896582960831069927871240177418776042507547080104492117900966587878262454577573400060917328987620964593499271145768641584888357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082F03AtanShifted.lo) = q11EdgeS000G008082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082F03AtanValue_exact : atanI q11EdgeS000G008082F03AtanArgument = q11EdgeS000G008082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082F03AtanArgument q11EdgeS000G008082F03AtanMagnitude q11EdgeS000G008082F03AtanPositive q11EdgeS000G008082F03AtanValue
    q11EdgeS000G008082F03AtanMagnitude_exact q11EdgeS000G008082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F03AtanArgument = N3.frac (1284030952169243547723) (3245582650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3245582650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3245582649999999999 rfl
  have hInt7 : (0 : Int) * 3245582650000000000 ≤ (1284030952169243547723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1284030952169243547723 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082F03AtanPositive.lo = N3.frac (660688653374050339975505222277737513438492688646966563254480444535151458970335068009400349036032605910946973670797484105183886391784750387241102947559353667483186536327218651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a971f4354176efa
  have hBridge10 : q11EdgeS000G008082F03AtanPositive.hi = N3.frac (660688653374433496790685444643427598776253682816896582960831069927871240177418776042507547080104492117900966587878262454577573400060917328987620964593499271145768641584888357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_194d539d129174dd
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1724329649977 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (660688653374050339975505222277737513438492688646966563254480444535151458970335068009400349036032605910946973670797484105183886391784750387241102947559353667483186536327218651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 230580335134010924054336449559288589300948281444326382990768688042004661399688179830042843694582357108924816949864615026855035869079259612371538372145767268587535535676850176 rfl
  have hInt13 : (660688653374050339975505222277737513438492688646966563254480444535151458970335068009400349036032605910946973670797484105183886391784750387241102947559353667483186536327218651 : Int) * 1099511627776 < ((1724329649977 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 190705036102222534616361064422423421589333549881416055415730911031967758197593435383434017187761507916394299297352366112031225048376190473591843128606923931412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G008082F03AtanPositive.lo) = N3.frac (1724329649977) 1099511627776 := root129_rdn_cert (1724329649977 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1724329649979 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (660688653374433496790685444643427598776253682816896582960831069927871240177418776042507547080104492117900966587878262454577573400060917328987620964593499271145768641584888357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 230580337450051745485186198843518037430468369455917594729194983803214203174029185156448973378865655085866897725558899015960672817257602815733285327832874083696921888300204031 rfl
  have hInt17 : (660688653374433496790685444643427598776253682816896582960831069927871240177418776042507547080104492117900966587878262454577573400060917328987620964593499271145768641584888357 : Int) * 1099511627776 ≤ (1724329649979 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 190705033786181713185511315138193973459813461869824843677304615270758216423252430057027887503478209939452218521658082122925588100197847270230096172919817116303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G008082F03AtanPositive.hi) = N3.frac (1724329649979) 1099511627776 := root129_rup_cert (1724329649979 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082F03AtanValue.lo = N3.frac (1724329649977) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G008082F03AtanValue.hi = N3.frac (1724329649979) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724329649977 : Int) * 1099511627776 = (1724329649977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082F03AtanPositive.lo) = q11EdgeS000G008082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724329649979 : Int) * 1099511627776 = (1724329649979 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082F03AtanPositive.hi) = q11EdgeS000G008082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082F03 : EV := ⟨⟨((1266313224129 : Rat) / 274877906944), ((5065252896523 : Rat) / 1099511627776)⟩, ⟨((976378038509 : Rat) / 549755813888), ((1952756077019 : Rat) / 1099511627776)⟩, ⟨((1724329649977 : Rat) / 1099511627776), ((1724329649979 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G008082F03AtU_exact : edge q11EdgeS000G008082F03U q11EdgeS000G008082Y = q11EdgeS000G008082F03 := by
  refine q11Edge082_exact q11EdgeS000G008082F03U q11EdgeS000G008082Y q11EdgeS000G008082F03LogArgument q11EdgeS000G008082F03AtanArgument q11EdgeS000G008082F03LogValue q11EdgeS000G008082F03AtanValue q11EdgeS000G008082F03
    q11EdgeS000G008082F03LogArgument_exact q11EdgeS000G008082F03AtanArgument_exact q11EdgeS000G008082F03LogValue_exact q11EdgeS000G008082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F03U = N3.frac (29532711899892601597629) (5000212520118395605000) := rfl
  have hBridge5 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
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
  have hInt17 : 0 < (5000212520118395605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000212520118395604999 rfl
  have hInt18 : (0 : Int) * 5000212520118395605000 ≤ (29532711899892601597629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29532711899892601597629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082F03LogValue.lo = N3.frac (976378038509) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G008082F03LogValue.hi = N3.frac (1952756077019) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (976378038509 : Int) * (549755813888 : Int) = (976378038509 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.lo) = N3.frac (976378038509) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952756077019 : Int) * (1099511627776 : Int) = (1952756077019 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.hi) = N3.frac (1952756077019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082F03AtanValue.lo = N3.frac (1724329649977) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G008082F03AtanValue.hi = N3.frac (1724329649979) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((976378038509 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426622224621 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.lo) - (1 : Rat)) = N3.frac (426622224621) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29532711899892601597629 : Int) * (426622224621 : Int) * (2748895903610656149947537162240000 : Int) = (12599311249823261144559742699023609 : Int) * 5000212520118395605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.lo) - (1 : Rat))) = N3.frac (12599311249823261144559742699023609) (2748895903610656149947537162240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (505311746987252968740356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (1724329649977 : Int) * (505311746987252968740356096 : Int) = (11830739989104435135859375 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082F03AtanValue.lo) = N3.frac (11830739989104435135859375) (505311746987252968740356096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (505311746987252968740356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12599311249823261144559742699023609 : Int) * 505311746987252968740356096 + (11830739989104435135859375 : Int) * 2748895903610656149947537162240000) * (2748895903610656149947537162240000 : Int) = (12663670475363989271698817699023609 : Int) * 2748895903610656149947537162240000 * 505311746987252968740356096 := rfl
  have hBridge57 : ((q11EdgeS000G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F03AtanValue.lo)) = N3.frac (12663670475363989271698817699023609) (2748895903610656149947537162240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952756077019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853244449243 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.hi) - (1 : Rat)) = N3.frac (853244449243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29532711899892601597629 : Int) * (853244449243 : Int) * (5497791807221312299895074324480000 : Int) = (25198622499676055001019377999644847 : Int) * 5000212520118395605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.hi) - (1 : Rat))) = N3.frac (25198622499676055001019377999644847) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (1724329649979 : Int) * (8590299698783300468586053632 : Int) = (201122579815008673562578125 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082F03AtanValue.hi) = N3.frac (201122579815008673562578125) (8590299698783300468586053632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25198622499676055001019377999644847 : Int) * 8590299698783300468586053632 + (201122579815008673562578125 : Int) * 5497791807221312299895074324480000) * (5497791807221312299895074324480000 : Int) = (25327340950757660552099427999644847 : Int) * 5497791807221312299895074324480000 * 8590299698783300468586053632 := rfl
  have hBridge77 : ((q11EdgeS000G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F03AtanValue.hi)) = N3.frac (25327340950757660552099427999644847) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748895903610656149947537162240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5065252896516 : Int) * 2748895903610656149947537162240000 ≤ (12663670475363989271698817699023609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1488343973496344591416154688323584 rfl
  have hInt80 : (12663670475363989271698817699023609 : Int) * 1099511627776 < ((5065252896516 : Int)+1) * 2748895903610656149947537162240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260551930114311558531382473916415 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F03AtanValue.lo))) = N3.frac (5065252896516) 1099511627776 := root129_rdn_cert (5065252896516 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497791807221312299895074324480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5065252896523 : Int)-1) * 5497791807221312299895074324480000 < (25327340950757660552099427999644847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2625650807034195335224783401910271 rfl
  have hInt84 : (25327340950757660552099427999644847 : Int) * 1099511627776 ≤ (5065252896523 : Int) * 5497791807221312299895074324480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2872141000187116964670290922569728 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F03AtanValue.hi))) = N3.frac (5065252896523) 1099511627776 := root129_rup_cert (5065252896523 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082F03.g.lo = N3.frac (1266313224129) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5065252896516 : Int) * 274877906944 = (1266313224129 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F03AtanValue.lo))) = q11EdgeS000G008082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082F03.g.hi = N3.frac (5065252896523) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5065252896523 : Int) * 1099511627776 = (5065252896523 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F03AtanValue.hi))) = q11EdgeS000G008082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082F03.l.lo = N3.frac (976378038509) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (976378038509 : Int) * 549755813888 = (976378038509 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.lo) = q11EdgeS000G008082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082F03.l.hi = N3.frac (1952756077019) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952756077019 : Int) * 1099511627776 = (1952756077019 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F03LogValue.hi) = q11EdgeS000G008082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082F03.a.lo = N3.frac (1724329649977) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724329649977 : Int) * 1099511627776 = (1724329649977 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G008082F03AtanValue.lo = q11EdgeS000G008082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082F03.a.hi = N3.frac (1724329649979) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724329649979 : Int) * 1099511627776 = (1724329649979 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G008082F03AtanValue.hi = q11EdgeS000G008082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082F03_exact : edge (q11EdgeS000G008082X + frequencyEdge 3) q11EdgeS000G008082Y = q11EdgeS000G008082F03 := by
  rw [q11EdgeS000G008082F03U_exact]
  exact q11EdgeS000G008082F03AtU_exact

end Li2Lean.P0.Q11Data
end
