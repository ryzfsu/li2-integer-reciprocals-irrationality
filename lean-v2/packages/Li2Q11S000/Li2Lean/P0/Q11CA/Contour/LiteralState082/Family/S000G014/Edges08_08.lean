/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G014.Coordinates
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
def q11EdgeS000G014082P08U : Rat := ((5781134012300060804239 : Rat) / 5000618474289343805000)
def q11EdgeS000G014082P08LogArgument : Rat := ((33437727173276338825200849839976555480369121 : Rat) / 25006185125403884629324626977491878025000000)
def q11EdgeS000G014082P08AtanArgument : Rat := ((5781134012300060804239 : Rat) / 127344827550000000000)
theorem q11EdgeS000G014082P08U_exact : q11EdgeS000G014082X - pinnedEdge 8 = q11EdgeS000G014082P08U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 32 - (40 : Int) * 5000618474289343805000) * (5000618474289343805000 : Int) = (5781134012300060804239 : Int) * 5000618474289343805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G014082X - pinnedEdge 8) = N3.frac (5781134012300060804239) (5000618474289343805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082P08U = N3.frac (5781134012300060804239) (5000618474289343805000) := rfl
  have hInt9 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5781134012300060804239 : Int) * 5000618474289343805000 = (5781134012300060804239 : Int) * 5000618474289343805000 := rfl
  have hBridge12 : (q11EdgeS000G014082X - pinnedEdge 8) = q11EdgeS000G014082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082P08LogArgument_exact : q11EdgeS000G014082P08U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082P08LogArgument := by
  have hBridge1 : q11EdgeS000G014082P08U = N3.frac (5781134012300060804239) (5000618474289343805000) := rfl
  have hInt2 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5781134012300060804239 : Int) * (5781134012300060804239 : Int) * (25006185125403884629324626977491878025000000 : Int) = (33421510468172599586198349839976555480369121 : Int) * 5000618474289343805000 * 5000618474289343805000 := rfl
  have hBridge6 : (q11EdgeS000G014082P08U * q11EdgeS000G014082P08U) = N3.frac (33421510468172599586198349839976555480369121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08U ^ 2) = (q11EdgeS000G014082P08U * q11EdgeS000G014082P08U) := pow_two q11EdgeS000G014082P08U
  have hBridge8 : (q11EdgeS000G014082P08U ^ 2) = N3.frac (33421510468172599586198349839976555480369121) (25006185125403884629324626977491878025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt10 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25468965510000000 : Int) * (25468965510000000 : Int) * (1000247405016155385172985079099675121 : Int) = (648668204149569560100000000000000 : Int) * 1000123694857868761 * 1000123694857868761 := rfl
  have hBridge14 : (q11EdgeS000G014082Y * q11EdgeS000G014082Y) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G014082Y ^ 2) = (q11EdgeS000G014082Y * q11EdgeS000G014082Y) := pow_two q11EdgeS000G014082Y
  have hBridge16 : (q11EdgeS000G014082Y ^ 2) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := hBridge15.trans hBridge14
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((33421510468172599586198349839976555480369121 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 25006185125403884629324626977491878025000000) * (25006185125403884629324626977491878025000000 : Int) = (33437727173276338825200849839976555480369121 : Int) * 25006185125403884629324626977491878025000000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082P08U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (33437727173276338825200849839976555480369121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082P08LogArgument = N3.frac (33437727173276338825200849839976555480369121) (25006185125403884629324626977491878025000000) := rfl
  have hInt23 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33437727173276338825200849839976555480369121 : Int) * 25006185125403884629324626977491878025000000 = (33437727173276338825200849839976555480369121 : Int) * 25006185125403884629324626977491878025000000 := rfl
  have hBridge26 : ((q11EdgeS000G014082P08U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082P08AtanArgument_exact : q11EdgeS000G014082P08U / q11EdgeS000G014082Y = q11EdgeS000G014082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G014082P08U = N3.frac (5781134012300060804239) (5000618474289343805000) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5781134012300060804239 : Int) * 1000123694857868761 * (127344827550000000000 : Int) = (5781134012300060804239 : Int) * 5000618474289343805000 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082P08U / q11EdgeS000G014082Y) = N3.frac (5781134012300060804239) (127344827550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082P08AtanArgument = N3.frac (5781134012300060804239) (127344827550000000000) := rfl
  have hInt10 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5781134012300060804239 : Int) * 127344827550000000000 = (5781134012300060804239 : Int) * 127344827550000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082P08U / q11EdgeS000G014082Y) = q11EdgeS000G014082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082P08LogK : Int := 1
def q11EdgeS000G014082P08LogDown : Rat := ((735121523915 : Rat) / 1099511627776)
def q11EdgeS000G014082P08LogUp : Rat := ((183780380979 : Rat) / 274877906944)
def q11EdgeS000G014082P08LogY : Rat := ((-364390103861 : Rat) / 1834633151691)
theorem q11EdgeS000G014082P08LogK_exact : logRed q11EdgeS000G014082P08LogArgument = q11EdgeS000G014082P08LogK := by
  have hBridge1 : q11EdgeS000G014082P08LogArgument = N3.frac (33437727173276338825200849839976555480369121) (25006185125403884629324626977491878025000000) := rfl
  have hInt2 : (25006185125403884629324626977491878025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6757226195288303000602303917412183672837281 : Int) * 33437727173276338825200849839976555480369121 + (-9035615981928672190822170995778930878418050 : Int) * 25006185125403884629324626977491878025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082P08LogArgument.num = (33437727173276338825200849839976555480369121 : Int) ∧ q11EdgeS000G014082P08LogArgument.den = (25006185125403884629324626977491878025000000 : Nat) := N3.canonical hInt2 (6757226195288303000602303917412183672837281) (-9035615981928672190822170995778930878418050) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33437727173276338825200849839976555480369121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33437727173276338825200849839976555480369121 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33437727173276338825200849839976555480369121 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25006185125403884629324626977491878025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25006185125403884629324626977491878025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25006185125403884629324626977491878025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33437727173276338825200849839976555480369121 : Int) * 1 * (25006185125403884629324626977491878025000000 : Int) = (33437727173276338825200849839976555480369121 : Int) * 25006185125403884629324626977491878025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082P08LogArgument / pow2z (0 : Int)) = N3.frac (33437727173276338825200849839976555480369121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt41 : (4 : Int) * 25006185125403884629324626977491878025000000 < (33437727173276338825200849839976555480369121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288441018213477958304041609962154341107362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G014082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G014082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33437727173276338825200849839976555480369121 : Int) - (Nat.log2 25006185125403884629324626977491878025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G014082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G014082P08LogDown_exact : rdn (q11EdgeS000G014082P08LogArgument / pow2z q11EdgeS000G014082P08LogK) = q11EdgeS000G014082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G014082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P08LogArgument = N3.frac (33437727173276338825200849839976555480369121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50012370250807769258649253954983756050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33437727173276338825200849839976555480369121 : Int) * 1 * (50012370250807769258649253954983756050000000 : Int) = (33437727173276338825200849839976555480369121 : Int) * 25006185125403884629324626977491878025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P08LogArgument / pow2z q11EdgeS000G014082P08LogK) = N3.frac (33437727173276338825200849839976555480369121) (50012370250807769258649253954983756050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50012370250807769258649253954983756050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735121523915 : Int) * 50012370250807769258649253954983756050000000 ≤ (33437727173276338825200849839976555480369121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43836411622364575825672077351624908286304896 rfl
  have hInt18 : (33437727173276338825200849839976555480369121 : Int) * 1099511627776 < ((735121523915 : Int)+1) * 50012370250807769258649253954983756050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6175958628443193432977176603358847763695103 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082P08LogArgument / pow2z q11EdgeS000G014082P08LogK)) = N3.frac (735121523915) 1099511627776 := root129_rdn_cert (735121523915 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P08LogDown = N3.frac (735121523915) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735121523915 : Int) * 1099511627776 = (735121523915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082P08LogArgument / pow2z q11EdgeS000G014082P08LogK)) = q11EdgeS000G014082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P08LogUp_exact : rup (q11EdgeS000G014082P08LogArgument / pow2z q11EdgeS000G014082P08LogK) = q11EdgeS000G014082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G014082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P08LogArgument = N3.frac (33437727173276338825200849839976555480369121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50012370250807769258649253954983756050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33437727173276338825200849839976555480369121 : Int) * 1 * (50012370250807769258649253954983756050000000 : Int) = (33437727173276338825200849839976555480369121 : Int) * 25006185125403884629324626977491878025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P08LogArgument / pow2z q11EdgeS000G014082P08LogK) = N3.frac (33437727173276338825200849839976555480369121) (50012370250807769258649253954983756050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50012370250807769258649253954983756050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735121523916 : Int)-1) * 50012370250807769258649253954983756050000000 < (33437727173276338825200849839976555480369121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43836411622364575825672077351624908286304895 rfl
  have hInt18 : (33437727173276338825200849839976555480369121 : Int) * 1099511627776 ≤ (735121523916 : Int) * 50012370250807769258649253954983756050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6175958628443193432977176603358847763695104 rfl
  have hBridge19 : (rup (q11EdgeS000G014082P08LogArgument / pow2z q11EdgeS000G014082P08LogK)) = N3.frac (735121523916) 1099511627776 := root129_rup_cert (735121523916 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P08LogUp = N3.frac (183780380979) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735121523916 : Int) * 274877906944 = (183780380979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082P08LogArgument / pow2z q11EdgeS000G014082P08LogK)) = q11EdgeS000G014082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P08LogY_exact : logCoordinate q11EdgeS000G014082P08LogDown = q11EdgeS000G014082P08LogY := by
  have hBridge1 : q11EdgeS000G014082P08LogDown = N3.frac (735121523915) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735121523915 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364390103861 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082P08LogDown - (1 : Rat)) = N3.frac (-364390103861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735121523915 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834633151691 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082P08LogDown + (1 : Rat)) = N3.frac (1834633151691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364390103861 : Int) * 1099511627776 * (1834633151691 : Int) = (-364390103861 : Int) * 1099511627776 * (1834633151691 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082P08LogDown - (1 : Rat)) / (q11EdgeS000G014082P08LogDown + (1 : Rat))) = N3.frac (-364390103861) (1834633151691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082P08LogDown = ((q11EdgeS000G014082P08LogDown - (1 : Rat)) / (q11EdgeS000G014082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082P08LogDown = N3.frac (-364390103861) (1834633151691) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt23 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364390103861 : Int) * 1834633151691 = (-364390103861 : Int) * 1834633151691 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082P08LogDown = q11EdgeS000G014082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082P08LogH0 : Rat := ((8026841105071439868460601645627042552147733356187036520692594895768479879581073282915434200820574175326598520405717075774332 : Rat) / 7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685)
def q11EdgeS000G014082P08LogH1 : Rat := ((803462450246785374808664840309352632977720575818465437225165735522075495280796776336031681766889407 : Rat) / 2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885)
def q11EdgeS000G014082P08LogH2 : Rat := ((143883790559369473395502335155303143828727226212834165426088495907090927072 : Rat) / 699096062792574306876351733376981245950895399587024303325136965742493830085)
def q11EdgeS000G014082P08LogH3 : Rat := ((42855873380392287687585501175730458011847668622637 : Rat) / 290781262693220603684717542819335106168384272193599)
def q11EdgeS000G014082P08LogH4 : Rat := ((1415544005342468269693340 : Rat) / 12341555604706723325918097)
def q11EdgeS000G014082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P08LogP1 : Rat := ((132780147791830367107321 : Rat) / 3365878801283651816159481)
def q11EdgeS000G014082P08LogP2 : Rat := ((17630567647620314714143424585688742645131797041 : Rat) / 11329140104930672870833151018935134006560426189361)
def q11EdgeS000G014082P08LogP3 : Rat := ((2340989377904888440655877522837113120425095351902108190762733637237161 : Rat) / 38132512515958598556891912729653522506412476341110416545007470858681481641)
def q11EdgeS000G014082P08LogP4 : Rat := ((310836915577316117669655019981039489140464458309698920883161949501042450480260397350016355681 : Rat) / 128349415517148577506187478195117799097241558522236239831178481798725711050359010534053691429588321)
def q11EdgeS000G014082P08LogP5 : Rat := ((41272971589512732941739657938421622880279652549608819828476495792228281709956930187178875676948769585889870235040601 : Rat) / 432008576846317393809828945476133943394952150664087157145045237537505287184902506876975184492616478585570901146923111021401)
def q11EdgeS000G014082P08LogP6 : Rat := ((5480231267463516583709831477182139009897394542282765219445353999832941569851494613014663633381497663627527873539048422270209113225359339921 : Rat) / 1454088510779739168161002514524876774825459122086307734446407739260027229499394017496285493050903682661956142793284351892289739359603453183020052881)
theorem q11EdgeS000G014082P08LogH6_exact : hsum (q11EdgeS000G014082P08LogY ^ 2) 6 0 = q11EdgeS000G014082P08LogH6 := by
  have hBridge1 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt2 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge6 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge8 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082P08LogH5_exact : hsum (q11EdgeS000G014082P08LogY ^ 2) 5 1 = q11EdgeS000G014082P08LogH5 := by
  have hBridge1 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt2 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge6 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge8 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132780147791830367107321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365878801283651816159481 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH6)) = q11EdgeS000G014082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P08LogY ^ 2) 5 0 q11EdgeS000G014082P08LogH6 q11EdgeS000G014082P08LogH5 q11EdgeS000G014082P08LogH6_exact hBridge32
theorem q11EdgeS000G014082P08LogH4_exact : hsum (q11EdgeS000G014082P08LogY ^ 2) 4 2 = q11EdgeS000G014082P08LogH4 := by
  have hBridge1 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt2 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge6 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge8 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P08LogH4 = N3.frac (1415544005342468269693340) (12341555604706723325918097) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37024666814120169977754291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132780147791830367107321 : Int) * (1 : Int) * (37024666814120169977754291 : Int) = (132780147791830367107321 : Int) * 3365878801283651816159481 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH5) = N3.frac (132780147791830367107321) (37024666814120169977754291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37024666814120169977754291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12341555604706723325918097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37024666814120169977754291 + (132780147791830367107321 : Int) * 9) * (12341555604706723325918097 : Int) = (1415544005342468269693340 : Int) * 9 * 37024666814120169977754291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH5)) = N3.frac (1415544005342468269693340) (12341555604706723325918097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12341555604706723325918097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12341555604706723325918097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1415544005342468269693340 : Int) * 12341555604706723325918097 = (1415544005342468269693340 : Int) * 12341555604706723325918097 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH5)) = q11EdgeS000G014082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P08LogY ^ 2) 4 1 q11EdgeS000G014082P08LogH5 q11EdgeS000G014082P08LogH4 q11EdgeS000G014082P08LogH5_exact hBridge32
theorem q11EdgeS000G014082P08LogH3_exact : hsum (q11EdgeS000G014082P08LogY ^ 2) 3 3 = q11EdgeS000G014082P08LogH3 := by
  have hBridge1 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt2 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge6 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge8 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P08LogH3 = N3.frac (42855873380392287687585501175730458011847668622637) (290781262693220603684717542819335106168384272193599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P08LogH4 = N3.frac (1415544005342468269693340) (12341555604706723325918097) := rfl
  have hInt19 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12341555604706723325918097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41540180384745800526388220402762158024054896027657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132780147791830367107321 : Int) * (1415544005342468269693340 : Int) * (41540180384745800526388220402762158024054896027657 : Int) = (187956142235212451599611538995471426827538942140 : Int) * 3365878801283651816159481 * 12341555604706723325918097 := rfl
  have hBridge23 : ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH4) = N3.frac (187956142235212451599611538995471426827538942140) (41540180384745800526388220402762158024054896027657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41540180384745800526388220402762158024054896027657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (290781262693220603684717542819335106168384272193599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41540180384745800526388220402762158024054896027657 + (187956142235212451599611538995471426827538942140 : Int) * 7) * (290781262693220603684717542819335106168384272193599 : Int) = (42855873380392287687585501175730458011847668622637 : Int) * 7 * 41540180384745800526388220402762158024054896027657 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH4)) = N3.frac (42855873380392287687585501175730458011847668622637) (290781262693220603684717542819335106168384272193599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (290781262693220603684717542819335106168384272193599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (290781262693220603684717542819335106168384272193599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42855873380392287687585501175730458011847668622637 : Int) * 290781262693220603684717542819335106168384272193599 = (42855873380392287687585501175730458011847668622637 : Int) * 290781262693220603684717542819335106168384272193599 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH4)) = q11EdgeS000G014082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P08LogY ^ 2) 3 2 q11EdgeS000G014082P08LogH4 q11EdgeS000G014082P08LogH3 q11EdgeS000G014082P08LogH4_exact hBridge32
theorem q11EdgeS000G014082P08LogH2_exact : hsum (q11EdgeS000G014082P08LogY ^ 2) 2 4 = q11EdgeS000G014082P08LogH2 := by
  have hBridge1 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt2 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge6 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge8 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P08LogH2 = N3.frac (143883790559369473395502335155303143828727226212834165426088495907090927072) (699096062792574306876351733376981245950895399587024303325136965742493830085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P08LogH3 = N3.frac (42855873380392287687585501175730458011847668622637) (290781262693220603684717542819335106168384272193599) := rfl
  have hInt19 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (290781262693220603684717542819335106168384272193599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139819212558514861375270346675396249190179079917404860665027393148498766017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132780147791830367107321 : Int) * (42855873380392287687585501175730458011847668622637 : Int) * (139819212558514861375270346675396249190179079917404860665027393148498766017 : Int) = (812915600170922404046397695981378927709629259085860952212220551718432211 : Int) * 3365878801283651816159481 * 290781262693220603684717542819335106168384272193599 := rfl
  have hBridge23 : ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH3) = N3.frac (812915600170922404046397695981378927709629259085860952212220551718432211) (139819212558514861375270346675396249190179079917404860665027393148498766017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139819212558514861375270346675396249190179079917404860665027393148498766017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (699096062792574306876351733376981245950895399587024303325136965742493830085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139819212558514861375270346675396249190179079917404860665027393148498766017 + (812915600170922404046397695981378927709629259085860952212220551718432211 : Int) * 5) * (699096062792574306876351733376981245950895399587024303325136965742493830085 : Int) = (143883790559369473395502335155303143828727226212834165426088495907090927072 : Int) * 5 * 139819212558514861375270346675396249190179079917404860665027393148498766017 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH3)) = N3.frac (143883790559369473395502335155303143828727226212834165426088495907090927072) (699096062792574306876351733376981245950895399587024303325136965742493830085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (699096062792574306876351733376981245950895399587024303325136965742493830085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (699096062792574306876351733376981245950895399587024303325136965742493830085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143883790559369473395502335155303143828727226212834165426088495907090927072 : Int) * 699096062792574306876351733376981245950895399587024303325136965742493830085 = (143883790559369473395502335155303143828727226212834165426088495907090927072 : Int) * 699096062792574306876351733376981245950895399587024303325136965742493830085 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH3)) = q11EdgeS000G014082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P08LogY ^ 2) 2 3 q11EdgeS000G014082P08LogH3 q11EdgeS000G014082P08LogH2 q11EdgeS000G014082P08LogH3_exact hBridge32
theorem q11EdgeS000G014082P08LogH1_exact : hsum (q11EdgeS000G014082P08LogY ^ 2) 1 5 = q11EdgeS000G014082P08LogH1 := by
  have hBridge1 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt2 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge6 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge8 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P08LogH1 = N3.frac (803462450246785374808664840309352632977720575818465437225165735522075495280796776336031681766889407) (2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P08LogH2 = N3.frac (143883790559369473395502335155303143828727226212834165426088495907090927072) (699096062792574306876351733376981245950895399587024303325136965742493830085) := rfl
  have hInt19 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (699096062792574306876351733376981245950895399587024303325136965742493830085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132780147791830367107321 : Int) * (143883790559369473395502335155303143828727226212834165426088495907090927072 : Int) * (2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885 : Int) = (19104910975321845604185806894743860716799940404799527145741680085418372195269489739036900808294112 : Int) * 3365878801283651816159481 * 699096062792574306876351733376981245950895399587024303325136965742493830085 := rfl
  have hBridge23 : ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH2) = N3.frac (19104910975321845604185806894743860716799940404799527145741680085418372195269489739036900808294112) (2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885 + (19104910975321845604185806894743860716799940404799527145741680085418372195269489739036900808294112 : Int) * 3) * (2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885 : Int) = (803462450246785374808664840309352632977720575818465437225165735522075495280796776336031681766889407 : Int) * 3 * 2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH2)) = N3.frac (803462450246785374808664840309352632977720575818465437225165735522075495280796776336031681766889407) (2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (803462450246785374808664840309352632977720575818465437225165735522075495280796776336031681766889407 : Int) * 2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885 = (803462450246785374808664840309352632977720575818465437225165735522075495280796776336031681766889407 : Int) * 2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH2)) = q11EdgeS000G014082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P08LogY ^ 2) 1 4 q11EdgeS000G014082P08LogH2 q11EdgeS000G014082P08LogH1 q11EdgeS000G014082P08LogH2_exact hBridge32
theorem q11EdgeS000G014082P08LogH0_exact : hsum (q11EdgeS000G014082P08LogY ^ 2) 0 6 = q11EdgeS000G014082P08LogH0 := by
  have hBridge1 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt2 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge6 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge8 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P08LogH0 = N3.frac (8026841105071439868460601645627042552147733356187036520692594895768479879581073282915434200820574175326598520405717075774332) (7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P08LogH1 = N3.frac (803462450246785374808664840309352632977720575818465437225165735522075495280796776336031681766889407) (2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885) := rfl
  have hInt19 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132780147791830367107321 : Int) * (803462450246785374808664840309352632977720575818465437225165735522075495280796776336031681766889407 : Int) * (7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685 : Int) = (106683862888954315280404311897920256573610594012105306366765540914216281191193990170889151789272067924465332712126707048647 : Int) * 3365878801283651816159481 * 2353072617814390587613437100243826316782761906240997730238272166309971369256581859790984342875785885 := rfl
  have hBridge23 : ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH1) = N3.frac (106683862888954315280404311897920256573610594012105306366765540914216281191193990170889151789272067924465332712126707048647) (7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685 + (106683862888954315280404311897920256573610594012105306366765540914216281191193990170889151789272067924465332712126707048647 : Int) * 1) * (7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685 : Int) = (8026841105071439868460601645627042552147733356187036520692594895768479879581073282915434200820574175326598520405717075774332 : Int) * 1 * 7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH1)) = N3.frac (8026841105071439868460601645627042552147733356187036520692594895768479879581073282915434200820574175326598520405717075774332) (7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8026841105071439868460601645627042552147733356187036520692594895768479879581073282915434200820574175326598520405717075774332 : Int) * 7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685 = (8026841105071439868460601645627042552147733356187036520692594895768479879581073282915434200820574175326598520405717075774332 : Int) * 7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P08LogY ^ 2) * q11EdgeS000G014082P08LogH1)) = q11EdgeS000G014082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P08LogY ^ 2) 0 5 q11EdgeS000G014082P08LogH1 q11EdgeS000G014082P08LogH0 q11EdgeS000G014082P08LogH1_exact hBridge32
theorem q11EdgeS000G014082P08LogP0_exact : (q11EdgeS000G014082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P08LogP0 := by
  have hBridge1 : q11EdgeS000G014082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082P08LogP1_exact : (q11EdgeS000G014082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P08LogP1 := by
  have hBridge1 : q11EdgeS000G014082P08LogP1 = N3.frac (132780147791830367107321) (3365878801283651816159481) := rfl
  have hBridge2 : q11EdgeS000G014082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt4 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge8 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge10 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132780147791830367107321 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1 * 3365878801283651816159481 := rfl
  have hBridge15 : (q11EdgeS000G014082P08LogP0 * (q11EdgeS000G014082P08LogY ^ 2)) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132780147791830367107321 : Int) * 3365878801283651816159481 = (132780147791830367107321 : Int) * 3365878801283651816159481 := rfl
  have hBridge19 : (q11EdgeS000G014082P08LogP0 * (q11EdgeS000G014082P08LogY ^ 2)) = q11EdgeS000G014082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P08LogY ^ 2) 0 q11EdgeS000G014082P08LogP0 q11EdgeS000G014082P08LogP1 q11EdgeS000G014082P08LogP0_exact hBridge19
theorem q11EdgeS000G014082P08LogP2_exact : (q11EdgeS000G014082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P08LogP2 := by
  have hBridge1 : q11EdgeS000G014082P08LogP2 = N3.frac (17630567647620314714143424585688742645131797041) (11329140104930672870833151018935134006560426189361) := rfl
  have hBridge2 : q11EdgeS000G014082P08LogP1 = N3.frac (132780147791830367107321) (3365878801283651816159481) := rfl
  have hBridge3 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt4 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge8 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge10 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge9.trans hBridge8
  have hInt11 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11329140104930672870833151018935134006560426189361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132780147791830367107321 : Int) * (132780147791830367107321 : Int) * (11329140104930672870833151018935134006560426189361 : Int) = (17630567647620314714143424585688742645131797041 : Int) * 3365878801283651816159481 * 3365878801283651816159481 := rfl
  have hBridge15 : (q11EdgeS000G014082P08LogP1 * (q11EdgeS000G014082P08LogY ^ 2)) = N3.frac (17630567647620314714143424585688742645131797041) (11329140104930672870833151018935134006560426189361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11329140104930672870833151018935134006560426189361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11329140104930672870833151018935134006560426189361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17630567647620314714143424585688742645131797041 : Int) * 11329140104930672870833151018935134006560426189361 = (17630567647620314714143424585688742645131797041 : Int) * 11329140104930672870833151018935134006560426189361 := rfl
  have hBridge19 : (q11EdgeS000G014082P08LogP1 * (q11EdgeS000G014082P08LogY ^ 2)) = q11EdgeS000G014082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P08LogY ^ 2) 1 q11EdgeS000G014082P08LogP1 q11EdgeS000G014082P08LogP2 q11EdgeS000G014082P08LogP1_exact hBridge19
theorem q11EdgeS000G014082P08LogP3_exact : (q11EdgeS000G014082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P08LogP3 := by
  have hBridge1 : q11EdgeS000G014082P08LogP3 = N3.frac (2340989377904888440655877522837113120425095351902108190762733637237161) (38132512515958598556891912729653522506412476341110416545007470858681481641) := rfl
  have hBridge2 : q11EdgeS000G014082P08LogP2 = N3.frac (17630567647620314714143424585688742645131797041) (11329140104930672870833151018935134006560426189361) := rfl
  have hBridge3 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt4 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge8 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge10 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge9.trans hBridge8
  have hInt11 : (11329140104930672870833151018935134006560426189361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38132512515958598556891912729653522506412476341110416545007470858681481641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17630567647620314714143424585688742645131797041 : Int) * (132780147791830367107321 : Int) * (38132512515958598556891912729653522506412476341110416545007470858681481641 : Int) = (2340989377904888440655877522837113120425095351902108190762733637237161 : Int) * 11329140104930672870833151018935134006560426189361 * 3365878801283651816159481 := rfl
  have hBridge15 : (q11EdgeS000G014082P08LogP2 * (q11EdgeS000G014082P08LogY ^ 2)) = N3.frac (2340989377904888440655877522837113120425095351902108190762733637237161) (38132512515958598556891912729653522506412476341110416545007470858681481641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38132512515958598556891912729653522506412476341110416545007470858681481641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38132512515958598556891912729653522506412476341110416545007470858681481641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2340989377904888440655877522837113120425095351902108190762733637237161 : Int) * 38132512515958598556891912729653522506412476341110416545007470858681481641 = (2340989377904888440655877522837113120425095351902108190762733637237161 : Int) * 38132512515958598556891912729653522506412476341110416545007470858681481641 := rfl
  have hBridge19 : (q11EdgeS000G014082P08LogP2 * (q11EdgeS000G014082P08LogY ^ 2)) = q11EdgeS000G014082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P08LogY ^ 2) 2 q11EdgeS000G014082P08LogP2 q11EdgeS000G014082P08LogP3 q11EdgeS000G014082P08LogP2_exact hBridge19
theorem q11EdgeS000G014082P08LogP4_exact : (q11EdgeS000G014082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P08LogP4 := by
  have hBridge1 : q11EdgeS000G014082P08LogP4 = N3.frac (310836915577316117669655019981039489140464458309698920883161949501042450480260397350016355681) (128349415517148577506187478195117799097241558522236239831178481798725711050359010534053691429588321) := rfl
  have hBridge2 : q11EdgeS000G014082P08LogP3 = N3.frac (2340989377904888440655877522837113120425095351902108190762733637237161) (38132512515958598556891912729653522506412476341110416545007470858681481641) := rfl
  have hBridge3 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt4 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge8 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge10 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge9.trans hBridge8
  have hInt11 : (38132512515958598556891912729653522506412476341110416545007470858681481641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128349415517148577506187478195117799097241558522236239831178481798725711050359010534053691429588321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2340989377904888440655877522837113120425095351902108190762733637237161 : Int) * (132780147791830367107321 : Int) * (128349415517148577506187478195117799097241558522236239831178481798725711050359010534053691429588321 : Int) = (310836915577316117669655019981039489140464458309698920883161949501042450480260397350016355681 : Int) * 38132512515958598556891912729653522506412476341110416545007470858681481641 * 3365878801283651816159481 := rfl
  have hBridge15 : (q11EdgeS000G014082P08LogP3 * (q11EdgeS000G014082P08LogY ^ 2)) = N3.frac (310836915577316117669655019981039489140464458309698920883161949501042450480260397350016355681) (128349415517148577506187478195117799097241558522236239831178481798725711050359010534053691429588321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128349415517148577506187478195117799097241558522236239831178481798725711050359010534053691429588321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128349415517148577506187478195117799097241558522236239831178481798725711050359010534053691429588321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310836915577316117669655019981039489140464458309698920883161949501042450480260397350016355681 : Int) * 128349415517148577506187478195117799097241558522236239831178481798725711050359010534053691429588321 = (310836915577316117669655019981039489140464458309698920883161949501042450480260397350016355681 : Int) * 128349415517148577506187478195117799097241558522236239831178481798725711050359010534053691429588321 := rfl
  have hBridge19 : (q11EdgeS000G014082P08LogP3 * (q11EdgeS000G014082P08LogY ^ 2)) = q11EdgeS000G014082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P08LogY ^ 2) 3 q11EdgeS000G014082P08LogP3 q11EdgeS000G014082P08LogP4 q11EdgeS000G014082P08LogP3_exact hBridge19
theorem q11EdgeS000G014082P08LogP5_exact : (q11EdgeS000G014082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P08LogP5 := by
  have hBridge1 : q11EdgeS000G014082P08LogP5 = N3.frac (41272971589512732941739657938421622880279652549608819828476495792228281709956930187178875676948769585889870235040601) (432008576846317393809828945476133943394952150664087157145045237537505287184902506876975184492616478585570901146923111021401) := rfl
  have hBridge2 : q11EdgeS000G014082P08LogP4 = N3.frac (310836915577316117669655019981039489140464458309698920883161949501042450480260397350016355681) (128349415517148577506187478195117799097241558522236239831178481798725711050359010534053691429588321) := rfl
  have hBridge3 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt4 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge8 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge10 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge9.trans hBridge8
  have hInt11 : (128349415517148577506187478195117799097241558522236239831178481798725711050359010534053691429588321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432008576846317393809828945476133943394952150664087157145045237537505287184902506876975184492616478585570901146923111021401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310836915577316117669655019981039489140464458309698920883161949501042450480260397350016355681 : Int) * (132780147791830367107321 : Int) * (432008576846317393809828945476133943394952150664087157145045237537505287184902506876975184492616478585570901146923111021401 : Int) = (41272971589512732941739657938421622880279652549608819828476495792228281709956930187178875676948769585889870235040601 : Int) * 128349415517148577506187478195117799097241558522236239831178481798725711050359010534053691429588321 * 3365878801283651816159481 := rfl
  have hBridge15 : (q11EdgeS000G014082P08LogP4 * (q11EdgeS000G014082P08LogY ^ 2)) = N3.frac (41272971589512732941739657938421622880279652549608819828476495792228281709956930187178875676948769585889870235040601) (432008576846317393809828945476133943394952150664087157145045237537505287184902506876975184492616478585570901146923111021401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432008576846317393809828945476133943394952150664087157145045237537505287184902506876975184492616478585570901146923111021401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432008576846317393809828945476133943394952150664087157145045237537505287184902506876975184492616478585570901146923111021401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41272971589512732941739657938421622880279652549608819828476495792228281709956930187178875676948769585889870235040601 : Int) * 432008576846317393809828945476133943394952150664087157145045237537505287184902506876975184492616478585570901146923111021401 = (41272971589512732941739657938421622880279652549608819828476495792228281709956930187178875676948769585889870235040601 : Int) * 432008576846317393809828945476133943394952150664087157145045237537505287184902506876975184492616478585570901146923111021401 := rfl
  have hBridge19 : (q11EdgeS000G014082P08LogP4 * (q11EdgeS000G014082P08LogY ^ 2)) = q11EdgeS000G014082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P08LogY ^ 2) 4 q11EdgeS000G014082P08LogP4 q11EdgeS000G014082P08LogP5 q11EdgeS000G014082P08LogP4_exact hBridge19
theorem q11EdgeS000G014082P08LogP6_exact : (q11EdgeS000G014082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P08LogP6 := by
  have hBridge1 : q11EdgeS000G014082P08LogP6 = N3.frac (5480231267463516583709831477182139009897394542282765219445353999832941569851494613014663633381497663627527873539048422270209113225359339921) (1454088510779739168161002514524876774825459122086307734446407739260027229499394017496285493050903682661956142793284351892289739359603453183020052881) := rfl
  have hBridge2 : q11EdgeS000G014082P08LogP5 = N3.frac (41272971589512732941739657938421622880279652549608819828476495792228281709956930187178875676948769585889870235040601) (432008576846317393809828945476133943394952150664087157145045237537505287184902506876975184492616478585570901146923111021401) := rfl
  have hBridge3 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hInt4 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge8 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge10 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge9.trans hBridge8
  have hInt11 : (432008576846317393809828945476133943394952150664087157145045237537505287184902506876975184492616478585570901146923111021401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1454088510779739168161002514524876774825459122086307734446407739260027229499394017496285493050903682661956142793284351892289739359603453183020052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41272971589512732941739657938421622880279652549608819828476495792228281709956930187178875676948769585889870235040601 : Int) * (132780147791830367107321 : Int) * (1454088510779739168161002514524876774825459122086307734446407739260027229499394017496285493050903682661956142793284351892289739359603453183020052881 : Int) = (5480231267463516583709831477182139009897394542282765219445353999832941569851494613014663633381497663627527873539048422270209113225359339921 : Int) * 432008576846317393809828945476133943394952150664087157145045237537505287184902506876975184492616478585570901146923111021401 * 3365878801283651816159481 := rfl
  have hBridge15 : (q11EdgeS000G014082P08LogP5 * (q11EdgeS000G014082P08LogY ^ 2)) = N3.frac (5480231267463516583709831477182139009897394542282765219445353999832941569851494613014663633381497663627527873539048422270209113225359339921) (1454088510779739168161002514524876774825459122086307734446407739260027229499394017496285493050903682661956142793284351892289739359603453183020052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1454088510779739168161002514524876774825459122086307734446407739260027229499394017496285493050903682661956142793284351892289739359603453183020052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1454088510779739168161002514524876774825459122086307734446407739260027229499394017496285493050903682661956142793284351892289739359603453183020052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5480231267463516583709831477182139009897394542282765219445353999832941569851494613014663633381497663627527873539048422270209113225359339921 : Int) * 1454088510779739168161002514524876774825459122086307734446407739260027229499394017496285493050903682661956142793284351892289739359603453183020052881 = (5480231267463516583709831477182139009897394542282765219445353999832941569851494613014663633381497663627527873539048422270209113225359339921 : Int) * 1454088510779739168161002514524876774825459122086307734446407739260027229499394017496285493050903682661956142793284351892289739359603453183020052881 := rfl
  have hBridge19 : (q11EdgeS000G014082P08LogP5 * (q11EdgeS000G014082P08LogY ^ 2)) = q11EdgeS000G014082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P08LogY ^ 2) 5 q11EdgeS000G014082P08LogP5 q11EdgeS000G014082P08LogP6 q11EdgeS000G014082P08LogP5_exact hBridge19
def q11EdgeS000G014082P08LogPositive : QI := ⟨((159737938719 : Rat) / 549755813888), ((79868970217 : Rat) / 274877906944)⟩
theorem q11EdgeS000G014082P08LogPositive_exact : logPos q11EdgeS000G014082P08LogArgument q11EdgeS000G014082P08LogK = q11EdgeS000G014082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082P08LogArgument q11EdgeS000G014082P08LogK q11EdgeS000G014082P08LogDown q11EdgeS000G014082P08LogUp q11EdgeS000G014082P08LogY q11EdgeS000G014082P08LogH0 q11EdgeS000G014082P08LogP6 q11EdgeS000G014082P08LogPositive
    q11EdgeS000G014082P08LogDown_exact q11EdgeS000G014082P08LogUp_exact q11EdgeS000G014082P08LogY_exact q11EdgeS000G014082P08LogH0_exact q11EdgeS000G014082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P08LogDown = N3.frac (735121523915) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G014082P08LogUp = N3.frac (183780380979) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G014082P08LogY = N3.frac (-364390103861) (1834633151691) := rfl
  have hBridge7 : q11EdgeS000G014082P08LogH0 = N3.frac (8026841105071439868460601645627042552147733356187036520692594895768479879581073282915434200820574175326598520405717075774332) (7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685) := rfl
  have hBridge8 : q11EdgeS000G014082P08LogP6 = N3.frac (5480231267463516583709831477182139009897394542282765219445353999832941569851494613014663633381497663627527873539048422270209113225359339921) (1454088510779739168161002514524876774825459122086307734446407739260027229499394017496285493050903682661956142793284351892289739359603453183020052881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735121523915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735121523914 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834633151691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834633151690 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364390103861 : Int) * 1 < (0 : Int) * 1834633151691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364390103860 rfl
  have hBridge16 : q11EdgeS000G014082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G014082P08LogY) = N3.frac (364390103861) (1834633151691) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364390103861) (1834633151691))
  have hInt18 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364390103861 : Int) * (8026841105071439868460601645627042552147733356187036520692594895768479879581073282915434200820574175326598520405717075774332 : Int) * (14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335 : Int) = (-2924901463952725987493174811836585552047379066276728344716974729722674852730636066731407305316920555172913658446488173099590044477895852 : Int) * 1834633151691 * 7920157242182485553180197333729122295574122762174931214325829354854263598389879292744545049031302107402133187693590368725685 := rfl
  have hBridge22 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogH0) = N3.frac (-2924901463952725987493174811836585552047379066276728344716974729722674852730636066731407305316920555172913658446488173099590044477895852) (14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2924901463952725987493174811836585552047379066276728344716974729722674852730636066731407305316920555172913658446488173099590044477895852 : Int) * (14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335 : Int) = (-5849802927905451974986349623673171104094758132553456689433949459445349705461272133462814610633841110345827316892976346199180088955791704 : Int) * 1 * 14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogH0)) = N3.frac (-5849802927905451974986349623673171104094758132553456689433949459445349705461272133462814610633841110345827316892976346199180088955791704) (14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1454088510779739168161002514524876774825459122086307734446407739260027229499394017496285493050903682661956142793284351892289739359603453183020052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2667718987369505497990138683740950682821439395579288706164722915811877912230952214493840651001501302417783110796060906821303824283850215321131045462722514571771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364390103861 : Int) * (5480231267463516583709831477182139009897394542282765219445353999832941569851494613014663633381497663627527873539048422270209113225359339921 : Int) * (2667718987369505497990138683740950682821439395579288706164722915811877912230952214493840651001501302417783110796060906821303824283850215321131045462722514571771 : Int) = (1996942040733330477966321392657206685430651304215711374343971000813037355287330508382495283683863560284963723857566328230149684174377398572859593534981 : Int) * 1834633151691 * 1454088510779739168161002514524876774825459122086307734446407739260027229499394017496285493050903682661956142793284351892289739359603453183020052881 := rfl
  have hBridge32 : ((-q11EdgeS000G014082P08LogY) * q11EdgeS000G014082P08LogP6) = N3.frac (1996942040733330477966321392657206685430651304215711374343971000813037355287330508382495283683863560284963723857566328230149684174377398572859593534981) (2667718987369505497990138683740950682821439395579288706164722915811877912230952214493840651001501302417783110796060906821303824283850215321131045462722514571771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834633151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364390103861 : Int) * (-364390103861 : Int) * (3365878801283651816159481 : Int) = (132780147791830367107321 : Int) * 1834633151691 * 1834633151691 := rfl
  have hBridge37 : (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) = N3.frac (132780147791830367107321) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G014082P08LogY ^ 2) = (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogY) := pow_two q11EdgeS000G014082P08LogY
  have hBridge39 : (q11EdgeS000G014082P08LogY ^ 2) = N3.frac (132780147791830367107321) (3365878801283651816159481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365878801283651816159481 - (132780147791830367107321 : Int) * 1) * (3365878801283651816159481 : Int) = (3233098653491821449052160 : Int) * 1 * 3365878801283651816159481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G014082P08LogY ^ 2)) = N3.frac (3233098653491821449052160) (3365878801283651816159481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2667718987369505497990138683740950682821439395579288706164722915811877912230952214493840651001501302417783110796060906821303824283850215321131045462722514571771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365878801283651816159481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2562480462062264677462726998855215713077327072177217340164239243739819031325245642587543569169904215806513123326592124106317562925460902920886741753905345986560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3233098653491821449052160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1996942040733330477966321392657206685430651304215711374343971000813037355287330508382495283683863560284963723857566328230149684174377398572859593534981 : Int) * 3365878801283651816159481 * (2562480462062264677462726998855215713077327072177217340164239243739819031325245642587543569169904215806513123326592124106317562925460902920886741753905345986560 : Int) = (1996942040733330477966321392657206685430651304215711374343971000813037355287330508382495283683863560284963723857566328230149684174377398572859593534981 : Int) * 2667718987369505497990138683740950682821439395579288706164722915811877912230952214493840651001501302417783110796060906821303824283850215321131045462722514571771 * (3233098653491821449052160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G014082P08LogY) * q11EdgeS000G014082P08LogP6) / ((1 : Rat) - (q11EdgeS000G014082P08LogY ^ 2))) = N3.frac (1996942040733330477966321392657206685430651304215711374343971000813037355287330508382495283683863560284963723857566328230149684174377398572859593534981) (2562480462062264677462726998855215713077327072177217340164239243739819031325245642587543569169904215806513123326592124106317562925460902920886741753905345986560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2562480462062264677462726998855215713077327072177217340164239243739819031325245642587543569169904215806513123326592124106317562925460902920886741753905345986560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1281240231031132338731363499427607856538663536088608670082119621869909515662622821293771784584952107903256561663296062053158781462730451460443370876952672993280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1996942040733330477966321392657206685430651304215711374343971000813037355287330508382495283683863560284963723857566328230149684174377398572859593534981 : Int) * (1281240231031132338731363499427607856538663536088608670082119621869909515662622821293771784584952107903256561663296062053158781462730451460443370876952672993280 : Int) = (1996942040733330477966321392657206685430651304215711374343971000813037355287330508382495283683863560284963723857566328230149684174377398572859593534981 : Int) * 1 * 2562480462062264677462726998855215713077327072177217340164239243739819031325245642587543569169904215806513123326592124106317562925460902920886741753905345986560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G014082P08LogY) * q11EdgeS000G014082P08LogP6) / ((1 : Rat) - (q11EdgeS000G014082P08LogY ^ 2)))) = N3.frac (1996942040733330477966321392657206685430651304215711374343971000813037355287330508382495283683863560284963723857566328230149684174377398572859593534981) (1281240231031132338731363499427607856538663536088608670082119621869909515662622821293771784584952107903256561663296062053158781462730451460443370876952672993280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G014082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G014082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G014082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G014082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183780380979 : Int) * 1099511627776 - (735121523915 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G014082P08LogUp - q11EdgeS000G014082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735121523915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735121523915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735121523915 : Int) = (1 : Int) * 1099511627776 * (735121523915 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G014082P08LogUp - q11EdgeS000G014082P08LogDown) / q11EdgeS000G014082P08LogDown) = N3.frac (1) (735121523915) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1281240231031132338731363499427607856538663536088608670082119621869909515662622821293771784584952107903256561663296062053158781462730451460443370876952672993280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5849802927905451974986349623673171104094758132553456689433949459445349705461272133462814610633841110345827316892976346199180088955791704 : Int) * 1281240231031132338731363499427607856538663536088608670082119621869909515662622821293771784584952107903256561663296062053158781462730451460443370876952672993280 - (1996942040733330477966321392657206685430651304215711374343971000813037355287330508382495283683863560284963723857566328230149684174377398572859593534981 : Int) * 14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335) * (14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080 : Int) = (-5673897012787451881373610549952145222540708643916459143157614833669573381053062641347060889586104318715552847884801203774576102331726838397424479774473486268983 : Int) * 14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335 * 1281240231031132338731363499427607856538663536088608670082119621869909515662622821293771784584952107903256561663296062053158781462730451460443370876952672993280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P08LogY) * q11EdgeS000G014082P08LogP6) / ((1 : Rat) - (q11EdgeS000G014082P08LogY ^ 2))))) = N3.frac (-5673897012787451881373610549952145222540708643916459143157614833669573381053062641347060889586104318715552847884801203774576102331726838397424479774473486268983) (14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G014082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1344074491628881046871661996240967409317521943757504975405055603081608264187703231261395419162223166173536508397699039705729159935954567533958156551979008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5673897012787451881373610549952145222540708643916459143157614833669573381053062641347060889586104318715552847884801203774576102331726838397424479774473486268983 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080) * (1344074491628881046871661996240967409317521943757504975405055603081608264187703231261395419162223166173536508397699039705729159935954567533958156551979008000000000000000000000 : Int) = (390536458832147002509491757883234295238810737325397929026582450728410393723437057593830012599083410788830109098899398046740007570786458254243175172106342321017490644508483961 : Int) * 14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P08LogY) * q11EdgeS000G014082P08LogP6) / ((1 : Rat) - (q11EdgeS000G014082P08LogY ^ 2))))) + ((q11EdgeS000G014082P08LogK : Rat) * L2.lo)) = N3.frac (390536458832147002509491757883234295238810737325397929026582450728410393723437057593830012599083410788830109098899398046740007570786458254243175172106342321017490644508483961) (1344074491628881046871661996240967409317521943757504975405055603081608264187703231261395419162223166173536508397699039705729159935954567533958156551979008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1281240231031132338731363499427607856538663536088608670082119621869909515662622821293771784584952107903256561663296062053158781462730451460443370876952672993280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5849802927905451974986349623673171104094758132553456689433949459445349705461272133462814610633841110345827316892976346199180088955791704 : Int) * 1281240231031132338731363499427607856538663536088608670082119621869909515662622821293771784584952107903256561663296062053158781462730451460443370876952672993280 + (1996942040733330477966321392657206685430651304215711374343971000813037355287330508382495283683863560284963723857566328230149684174377398572859593534981 : Int) * 14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335) * (14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080 : Int) = (-5673896968854726985240340034693074584082161564442130450411964598102211363166240825025789705171208077670554521615599278908116881268433786561121711171562428499401 : Int) * 14530583043113552241791061022428774575200329703471536495609730119083722855502918919844982712652227911816745790474840153374726270972883335 * 1281240231031132338731363499427607856538663536088608670082119621869909515662622821293771784584952107903256561663296062053158781462730451460443370876952672993280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P08LogY) * q11EdgeS000G014082P08LogP6) / ((1 : Rat) - (q11EdgeS000G014082P08LogY ^ 2))))) = N3.frac (-5673896968854726985240340034693074584082161564442130450411964598102211363166240825025789705171208077670554521615599278908116881268433786561121711171562428499401) (14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735121523915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5673896968854726985240340034693074584082161564442130450411964598102211363166240825025789705171208077670554521615599278908116881268433786561121711171562428499401 : Int) * 735121523915 + (1 : Int) * 14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080) * (14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080 : Int) = (-5673896968835555131223218284197981819956013393908291077491697551113765389117211466899613622106394352136184724197781793048716656468821245622846720673776036283849 : Int) * 14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080 * 735121523915 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P08LogY) * q11EdgeS000G014082P08LogP6) / ((1 : Rat) - (q11EdgeS000G014082P08LogY ^ 2))))) + ((q11EdgeS000G014082P08LogUp - q11EdgeS000G014082P08LogDown) / q11EdgeS000G014082P08LogDown)) = N3.frac (-5673896968835555131223218284197981819956013393908291077491697551113765389117211466899613622106394352136184724197781793048716656468821245622846720673776036283849) (14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G014082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1344074491628881046871661996240967409317521943757504975405055603081608264187703231261395419162223166173536508397699039705729159935954567533958156551979008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5673896968835555131223218284197981819956013393908291077491697551113765389117211466899613622106394352136184724197781793048716656468821245622846720673776036283849 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080) * (1344074491628881046871661996240967409317521943757504975405055603081608264187703231261395419162223166173536508397699039705729159935954567533958156551979008000000000000000000000 : Int) = (390536463023726511306611461967202062793164475013641008411180475235244680156347451336202169901176803887050897417290614697969414694466749378316442698426559925768970468540931719 : Int) * 14093642541342455726044998493703686421925298896974695370903315840569004672288851034231489630434473186935822178296256682584746596090034966064877079646479402926080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P08LogY) * q11EdgeS000G014082P08LogP6) / ((1 : Rat) - (q11EdgeS000G014082P08LogY ^ 2))))) + ((q11EdgeS000G014082P08LogUp - q11EdgeS000G014082P08LogDown) / q11EdgeS000G014082P08LogDown)) + ((q11EdgeS000G014082P08LogK : Rat) * L2.hi)) = N3.frac (390536463023726511306611461967202062793164475013641008411180475235244680156347451336202169901176803887050897417290614697969414694466749378316442698426559925768970468540931719) (1344074491628881046871661996240967409317521943757504975405055603081608264187703231261395419162223166173536508397699039705729159935954567533958156551979008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1344074491628881046871661996240967409317521943757504975405055603081608264187703231261395419162223166173536508397699039705729159935954567533958156551979008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319475877438 : Int) * 1344074491628881046871661996240967409317521943757504975405055603081608264187703231261395419162223166173536508397699039705729159935954567533958156551979008000000000000000000000 ≤ (390536458832147002509491757883234295238810737325397929026582450728410393723437057593830012599083410788830109098899398046740007570786458254243175172106342321017490644508483961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1238204374678218374208899323935940717286848815776241318994771970254730619289765933935744605963616458168789546199835968296260912605674866800891159798597571110374555401098100736 rfl
  have hInt115 : (390536458832147002509491757883234295238810737325397929026582450728410393723437057593830012599083410788830109098899398046740007570786458254243175172106342321017490644508483961 : Int) * 1099511627776 < ((319475877438 : Int)+1) * 1344074491628881046871661996240967409317521943757504975405055603081608264187703231261395419162223166173536508397699039705729159935954567533958156551979008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105870116950662672662762672305026692030673127981263656410283632826877644897937297325650813198606708004746962197863071409468247330279700733066996753381436889625444598901899263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P08LogY) * q11EdgeS000G014082P08LogP6) / ((1 : Rat) - (q11EdgeS000G014082P08LogY ^ 2))))) + ((q11EdgeS000G014082P08LogK : Rat) * L2.lo))) = N3.frac (319475877438) 1099511627776 := root129_rdn_cert (319475877438 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1344074491628881046871661996240967409317521943757504975405055603081608264187703231261395419162223166173536508397699039705729159935954567533958156551979008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319475880868 : Int)-1) * 1344074491628881046871661996240967409317521943757504975405055603081608264187703231261395419162223166173536508397699039705729159935954567533958156551979008000000000000000000000 < (390536463023726511306611461967202062793164475013641008411180475235244680156347451336202169901176803887050897417290614697969414694466749378316442698426559925768970468540931719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1097181249292706228966749302062970848813971103017842924002414915956732360480080997416283516500162462508354628264149915508098541856825950209835725081410512377113234041359826943 rfl
  have hInt119 : (390536463023726511306611461967202062793164475013641008411180475235244680156347451336202169901176803887050897417290614697969414694466749378316442698426559925768970468540931719 : Int) * 1099511627776 ≤ (319475880868 : Int) * 1344074491628881046871661996240967409317521943757504975405055603081608264187703231261395419162223166173536508397699039705729159935954567533958156551979008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246893242336174817904912694177996560503550840739662051402640687124875903707622233845111902662060703665181880133549124197630618079128617324122431470568495622886765958640173056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P08LogY) * q11EdgeS000G014082P08LogP6) / ((1 : Rat) - (q11EdgeS000G014082P08LogY ^ 2))))) + ((q11EdgeS000G014082P08LogUp - q11EdgeS000G014082P08LogDown) / q11EdgeS000G014082P08LogDown)) + ((q11EdgeS000G014082P08LogK : Rat) * L2.hi))) = N3.frac (319475880868) 1099511627776 := root129_rup_cert (319475880868 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G014082P08LogPositive.lo = N3.frac (159737938719) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G014082P08LogPositive.hi = N3.frac (79868970217) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319475877438 : Int) * 549755813888 = (159737938719 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P08LogY) * q11EdgeS000G014082P08LogP6) / ((1 : Rat) - (q11EdgeS000G014082P08LogY ^ 2))))) + ((q11EdgeS000G014082P08LogK : Rat) * L2.lo))) = q11EdgeS000G014082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319475880868 : Int) * 274877906944 = (79868970217 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G014082P08LogY * q11EdgeS000G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P08LogY) * q11EdgeS000G014082P08LogP6) / ((1 : Rat) - (q11EdgeS000G014082P08LogY ^ 2))))) + ((q11EdgeS000G014082P08LogUp - q11EdgeS000G014082P08LogDown) / q11EdgeS000G014082P08LogDown)) + ((q11EdgeS000G014082P08LogK : Rat) * L2.hi))) = q11EdgeS000G014082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G014082P08LogValue : QI := ⟨((159737938719 : Rat) / 549755813888), ((79868970217 : Rat) / 274877906944)⟩
theorem q11EdgeS000G014082P08LogValue_exact : logI q11EdgeS000G014082P08LogArgument = q11EdgeS000G014082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082P08LogArgument q11EdgeS000G014082P08LogK q11EdgeS000G014082P08LogPositive q11EdgeS000G014082P08LogValue q11EdgeS000G014082P08LogK_exact q11EdgeS000G014082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P08LogArgument = N3.frac (33437727173276338825200849839976555480369121) (25006185125403884629324626977491878025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt7 : (0 : Int) * 25006185125403884629324626977491878025000000 < (33437727173276338825200849839976555480369121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33437727173276338825200849839976555480369120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P08LogPositive.lo = N3.frac (159737938719) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G014082P08LogPositive.hi = N3.frac (79868970217) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G014082P08LogValue.lo = N3.frac (159737938719) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G014082P08LogValue.hi = N3.frac (79868970217) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159737938719 : Int) * 549755813888 = (159737938719 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G014082P08LogPositive.lo = q11EdgeS000G014082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79868970217 : Int) * 274877906944 = (79868970217 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G014082P08LogPositive.hi = q11EdgeS000G014082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082P08AtanMagnitude : Rat := ((5781134012300060804239 : Rat) / 127344827550000000000)
def q11EdgeS000G014082P08AtanReduced : Rat := ((127344827550000000000 : Rat) / 5781134012300060804239)
def q11EdgeS000G014082P08AtanRatio : Rat := ((127344827550000000000 : Rat) / 5781134012300060804239)
def q11EdgeS000G014082P08AtanDown : Rat := ((6054915797 : Rat) / 274877906944)
def q11EdgeS000G014082P08AtanUp : Rat := ((24219663189 : Rat) / 1099511627776)
def q11EdgeS000G014082P08AtanIndex : Nat := 0
theorem q11EdgeS000G014082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082P08AtanArgument = q11EdgeS000G014082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082P08AtanArgument = N3.frac (5781134012300060804239) (127344827550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (0 : Int) * 127344827550000000000 ≤ (5781134012300060804239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781134012300060804239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082P08AtanMagnitude = N3.frac (5781134012300060804239) (127344827550000000000) := rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781134012300060804239 : Int) * 127344827550000000000 = (5781134012300060804239 : Int) * 127344827550000000000 := rfl
  have hBridge11 : q11EdgeS000G014082P08AtanArgument = q11EdgeS000G014082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082P08AtanMagnitude = q11EdgeS000G014082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G014082P08AtanMagnitude = N3.frac (5781134012300060804239) (127344827550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (1 : Int) * 127344827550000000000 < (5781134012300060804239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5653789184750060804238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5781134012300060804239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781134012300060804239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 127344827550000000000 * (5781134012300060804239 : Int) = (127344827550000000000 : Int) * 1 * (5781134012300060804239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082P08AtanMagnitude) = N3.frac (127344827550000000000) (5781134012300060804239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082P08AtanReduced = N3.frac (127344827550000000000) (5781134012300060804239) := rfl
  have hInt14 : (5781134012300060804239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5781134012300060804239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (127344827550000000000 : Int) * 5781134012300060804239 = (127344827550000000000 : Int) * 5781134012300060804239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082P08AtanMagnitude) = q11EdgeS000G014082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082P08AtanIndex_exact : atIdx q11EdgeS000G014082P08AtanReduced = q11EdgeS000G014082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G014082P08AtanReduced = N3.frac (127344827550000000000) (5781134012300060804239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5781134012300060804239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5781134012300060804238 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (127344827550000000000 : Int) * 8 < (1 : Int) * 5781134012300060804239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4762375391900060804238 rfl
  have hBridge13 : q11EdgeS000G014082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082P08AtanIndex]
theorem q11EdgeS000G014082P08AtanRatio_exact : (q11EdgeS000G014082P08AtanReduced - (q11EdgeS000G014082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082P08AtanReduced * ((q11EdgeS000G014082P08AtanIndex : Rat) / 4)) = q11EdgeS000G014082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G014082P08AtanReduced = N3.frac (127344827550000000000) (5781134012300060804239) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5781134012300060804239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5781134012300060804239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((127344827550000000000 : Int) * 1 - (0 : Int) * 5781134012300060804239) * (5781134012300060804239 : Int) = (127344827550000000000 : Int) * 5781134012300060804239 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082P08AtanReduced - ((q11EdgeS000G014082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (127344827550000000000) (5781134012300060804239) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5781134012300060804239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127344827550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5781134012300060804239 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082P08AtanReduced * ((q11EdgeS000G014082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082P08AtanReduced * ((q11EdgeS000G014082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5781134012300060804239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5781134012300060804239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (127344827550000000000 : Int) * 1 * (5781134012300060804239 : Int) = (127344827550000000000 : Int) * 5781134012300060804239 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P08AtanReduced - ((q11EdgeS000G014082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P08AtanReduced * ((q11EdgeS000G014082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (127344827550000000000) (5781134012300060804239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082P08AtanRatio = N3.frac (127344827550000000000) (5781134012300060804239) := rfl
  have hInt35 : (5781134012300060804239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5781134012300060804239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (127344827550000000000 : Int) * 5781134012300060804239 = (127344827550000000000 : Int) * 5781134012300060804239 := rfl
  have hBridge38 : ((q11EdgeS000G014082P08AtanReduced - ((q11EdgeS000G014082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P08AtanReduced * ((q11EdgeS000G014082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082P08AtanDown_exact : rdn q11EdgeS000G014082P08AtanRatio = q11EdgeS000G014082P08AtanDown := by
  have hBridge1 : q11EdgeS000G014082P08AtanRatio = N3.frac (127344827550000000000) (5781134012300060804239) := rfl
  have hInt2 : 0 < (5781134012300060804239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24219663188 : Int) * 5781134012300060804239 ≤ (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5755988158211017346068 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 < ((24219663188 : Int)+1) * 5781134012300060804239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25145854089043458170 rfl
  have hBridge5 : (rdn q11EdgeS000G014082P08AtanRatio) = N3.frac (24219663188) 1099511627776 := root129_rdn_cert (24219663188 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24219663188 : Int) * 274877906944 = (6054915797 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082P08AtanRatio) = q11EdgeS000G014082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082P08AtanUp_exact : rup q11EdgeS000G014082P08AtanRatio = q11EdgeS000G014082P08AtanUp := by
  have hBridge1 : q11EdgeS000G014082P08AtanRatio = N3.frac (127344827550000000000) (5781134012300060804239) := rfl
  have hInt2 : 0 < (5781134012300060804239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24219663189 : Int)-1) * 5781134012300060804239 < (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5755988158211017346067 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 ≤ (24219663189 : Int) * 5781134012300060804239 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25145854089043458171 rfl
  have hBridge5 : (rup q11EdgeS000G014082P08AtanRatio) = N3.frac (24219663189) 1099511627776 := root129_rup_cert (24219663189 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P08AtanUp = N3.frac (24219663189) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24219663189 : Int) * 1099511627776 = (24219663189 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082P08AtanRatio) = q11EdgeS000G014082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082P08AtanH0 : Rat := ((1218802464065598284800559213533714331257329251494228849045549422266991642515490012338378939493175046071071488952524059 : Rat) / (495 * 2 ^ 380))
def q11EdgeS000G014082P08AtanH1 : Rat := ((5376209885301048986927377392343966210454540437190325101441064245381946204123676121850678198029 : Rat) / (495 * 2 ^ 304))
def q11EdgeS000G014082P08AtanH2 : Rat := ((42689760388538057447125387173857958338759507079084802363620153589635979 : Rat) / (495 * 2 ^ 228))
def q11EdgeS000G014082P08AtanH3 : Rat := ((564976873074346078668331316610687084025646249359 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G014082P08AtanH4 : Rat := ((830806542937278716303615 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G014082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P08AtanP1 : Rat := ((36662005308760145209 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G014082P08AtanP2 : Rat := ((1344102633259557070238995359482765653681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G014082P08AtanP3 : Rat := ((49277497876080371827907513058348771337256968768463365364329 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G014082P08AtanP4 : Rat := ((1806611888735275372111369076622184437028202003132446532001783209332043228849761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G014082P08AtanP5 : Rat := ((66234014655681858470933248897675733958908040987459337333840900109746464676605793267122424404945049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G014082P08AtanP6 : Rat := ((2428271796927105556534011884145168882172655192970538336995630492207656664294627445511402613553571696014203746905620241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G014082P08AtanH6_exact : hsum (-q11EdgeS000G014082P08AtanDown ^ 2) 6 0 = q11EdgeS000G014082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6054915797 : Int) * (6054915797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08AtanDown ^ 2) = (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) := pow_two q11EdgeS000G014082P08AtanDown
  have hBridge8 : (q11EdgeS000G014082P08AtanDown ^ 2) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P08AtanDown ^ 2)) = N3.frac (-36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082P08AtanH5_exact : hsum (-q11EdgeS000G014082P08AtanDown ^ 2) 5 1 = q11EdgeS000G014082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6054915797 : Int) * (6054915797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08AtanDown ^ 2) = (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) := pow_two q11EdgeS000G014082P08AtanDown
  have hBridge8 : (q11EdgeS000G014082P08AtanDown ^ 2) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P08AtanDown ^ 2)) = N3.frac (-36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-36662005308760145209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH6)) = q11EdgeS000G014082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P08AtanDown ^ 2) 5 0 q11EdgeS000G014082P08AtanH6 q11EdgeS000G014082P08AtanH5 q11EdgeS000G014082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_63eae356212cfd6b : q11EdgeS000G014082P08AtanH4 = N3.frac (830806542937278716303615) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanH4_exact : hsum (-q11EdgeS000G014082P08AtanDown ^ 2) 4 2 = q11EdgeS000G014082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6054915797 : Int) * (6054915797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08AtanDown ^ 2) = (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) := pow_two q11EdgeS000G014082P08AtanDown
  have hBridge8 : (q11EdgeS000G014082P08AtanDown ^ 2) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P08AtanDown ^ 2)) = N3.frac (-36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P08AtanH4 = N3.frac (830806542937278716303615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_63eae356212cfd6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-36662005308760145209 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-36662005308760145209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH5) = N3.frac (-36662005308760145209) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-36662005308760145209 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830806542937278716303615 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH5)) = N3.frac (830806542937278716303615) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830806542937278716303615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830806542937278716303615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH5)) = q11EdgeS000G014082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P08AtanDown ^ 2) 4 1 q11EdgeS000G014082P08AtanH5 q11EdgeS000G014082P08AtanH4 q11EdgeS000G014082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_135c2023b10d5d39 : q11EdgeS000G014082P08AtanH3 = N3.frac (564976873074346078668331316610687084025646249359) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanH3_exact : hsum (-q11EdgeS000G014082P08AtanDown ^ 2) 3 3 = q11EdgeS000G014082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6054915797 : Int) * (6054915797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08AtanDown ^ 2) = (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) := pow_two q11EdgeS000G014082P08AtanDown
  have hBridge8 : (q11EdgeS000G014082P08AtanDown ^ 2) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P08AtanDown ^ 2)) = N3.frac (-36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P08AtanH3 = N3.frac (564976873074346078668331316610687084025646249359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_135c2023b10d5d39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P08AtanH4 = N3.frac (830806542937278716303615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_63eae356212cfd6b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-36662005308760145209 : Int) * (830806542937278716303615 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-30459033887719175821418184473284283131630535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH4) = N3.frac (-30459033887719175821418184473284283131630535) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-30459033887719175821418184473284283131630535 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564976873074346078668331316610687084025646249359 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH4)) = N3.frac (564976873074346078668331316610687084025646249359) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564976873074346078668331316610687084025646249359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564976873074346078668331316610687084025646249359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH4)) = q11EdgeS000G014082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P08AtanDown ^ 2) 3 2 q11EdgeS000G014082P08AtanH4 q11EdgeS000G014082P08AtanH3 q11EdgeS000G014082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_38018f436700c620 : q11EdgeS000G014082P08AtanH2 = N3.frac (42689760388538057447125387173857958338759507079084802363620153589635979) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanH2_exact : hsum (-q11EdgeS000G014082P08AtanDown ^ 2) 2 4 = q11EdgeS000G014082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6054915797 : Int) * (6054915797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08AtanDown ^ 2) = (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) := pow_two q11EdgeS000G014082P08AtanDown
  have hBridge8 : (q11EdgeS000G014082P08AtanDown ^ 2) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P08AtanDown ^ 2)) = N3.frac (-36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P08AtanH2 = N3.frac (42689760388538057447125387173857958338759507079084802363620153589635979) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_38018f436700c620
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P08AtanH3 = N3.frac (564976873074346078668331316610687084025646249359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_135c2023b10d5d39
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-36662005308760145209 : Int) * (564976873074346078668331316610687084025646249359 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-2959026445711197525432944796227329656345937243892889289593009024433 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH3) = N3.frac (-2959026445711197525432944796227329656345937243892889289593009024433) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-2959026445711197525432944796227329656345937243892889289593009024433 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42689760388538057447125387173857958338759507079084802363620153589635979 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH3)) = N3.frac (42689760388538057447125387173857958338759507079084802363620153589635979) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42689760388538057447125387173857958338759507079084802363620153589635979 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42689760388538057447125387173857958338759507079084802363620153589635979 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH3)) = q11EdgeS000G014082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P08AtanDown ^ 2) 2 3 q11EdgeS000G014082P08AtanH3 q11EdgeS000G014082P08AtanH2 q11EdgeS000G014082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b25a3194c87ea86b : q11EdgeS000G014082P08AtanH1 = N3.frac (5376209885301048986927377392343966210454540437190325101441064245381946204123676121850678198029) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanH1_exact : hsum (-q11EdgeS000G014082P08AtanDown ^ 2) 1 5 = q11EdgeS000G014082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6054915797 : Int) * (6054915797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08AtanDown ^ 2) = (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) := pow_two q11EdgeS000G014082P08AtanDown
  have hBridge8 : (q11EdgeS000G014082P08AtanDown ^ 2) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P08AtanDown ^ 2)) = N3.frac (-36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P08AtanH1 = N3.frac (5376209885301048986927377392343966210454540437190325101441064245381946204123676121850678198029) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b25a3194c87ea86b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P08AtanH2 = N3.frac (42689760388538057447125387173857958338759507079084802363620153589635979) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_38018f436700c620
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-36662005308760145209 : Int) * (42689760388538057447125387173857958338759507079084802363620153589635979 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-1565092221994280821319225056792134721336122087746600238346540913620427251532782473490874611 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH2) = N3.frac (-1565092221994280821319225056792134721336122087746600238346540913620427251532782473490874611) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-1565092221994280821319225056792134721336122087746600238346540913620427251532782473490874611 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5376209885301048986927377392343966210454540437190325101441064245381946204123676121850678198029 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH2)) = N3.frac (5376209885301048986927377392343966210454540437190325101441064245381946204123676121850678198029) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5376209885301048986927377392343966210454540437190325101441064245381946204123676121850678198029 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5376209885301048986927377392343966210454540437190325101441064245381946204123676121850678198029 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH2)) = q11EdgeS000G014082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P08AtanDown ^ 2) 1 4 q11EdgeS000G014082P08AtanH2 q11EdgeS000G014082P08AtanH1 q11EdgeS000G014082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3bd48822d64c5fe2 : q11EdgeS000G014082P08AtanH0 = N3.frac (1218802464065598284800559213533714331257329251494228849045549422266991642515490012338378939493175046071071488952524059) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanH0_exact : hsum (-q11EdgeS000G014082P08AtanDown ^ 2) 0 6 = q11EdgeS000G014082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6054915797 : Int) * (6054915797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P08AtanDown ^ 2) = (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) := pow_two q11EdgeS000G014082P08AtanDown
  have hBridge8 : (q11EdgeS000G014082P08AtanDown ^ 2) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P08AtanDown ^ 2)) = N3.frac (-36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P08AtanH0 = N3.frac (1218802464065598284800559213533714331257329251494228849045549422266991642515490012338378939493175046071071488952524059) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3bd48822d64c5fe2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P08AtanH1 = N3.frac (5376209885301048986927377392343966210454540437190325101441064245381946204123676121850678198029) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b25a3194c87ea86b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-36662005308760145209 : Int) * (5376209885301048986927377392343966210454540437190325101441064245381946204123676121850678198029 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-197102635355915829323589564478720837325182185795907244100904926860374790204940952249922767327031566383564497593061 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH1) = N3.frac (-197102635355915829323589564478720837325182185795907244100904926860374790204940952249922767327031566383564497593061) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-197102635355915829323589564478720837325182185795907244100904926860374790204940952249922767327031566383564497593061 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1218802464065598284800559213533714331257329251494228849045549422266991642515490012338378939493175046071071488952524059 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH1)) = N3.frac (1218802464065598284800559213533714331257329251494228849045549422266991642515490012338378939493175046071071488952524059) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1218802464065598284800559213533714331257329251494228849045549422266991642515490012338378939493175046071071488952524059 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1218802464065598284800559213533714331257329251494228849045549422266991642515490012338378939493175046071071488952524059 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P08AtanDown ^ 2)) * q11EdgeS000G014082P08AtanH1)) = q11EdgeS000G014082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P08AtanDown ^ 2) 0 5 q11EdgeS000G014082P08AtanH1 q11EdgeS000G014082P08AtanH0 q11EdgeS000G014082P08AtanH1_exact hBridge33
theorem q11EdgeS000G014082P08AtanP0_exact : (q11EdgeS000G014082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G014082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1d1e522f7d8b6b15 : q11EdgeS000G014082P08AtanP1 = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanP1_exact : (q11EdgeS000G014082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G014082P08AtanP1 = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1d1e522f7d8b6b15
  have hBridge2 : q11EdgeS000G014082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6054915797 : Int) * (6054915797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P08AtanDown ^ 2) = (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) := pow_two q11EdgeS000G014082P08AtanDown
  have hBridge10 : (q11EdgeS000G014082P08AtanDown ^ 2) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (36662005308760145209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P08AtanP0 * (q11EdgeS000G014082P08AtanDown ^ 2)) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36662005308760145209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (36662005308760145209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P08AtanP0 * (q11EdgeS000G014082P08AtanDown ^ 2)) = q11EdgeS000G014082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P08AtanDown ^ 2) 0 q11EdgeS000G014082P08AtanP0 q11EdgeS000G014082P08AtanP1 q11EdgeS000G014082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2f82e5e5831ad546 : q11EdgeS000G014082P08AtanP2 = N3.frac (1344102633259557070238995359482765653681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanP2_exact : (q11EdgeS000G014082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G014082P08AtanP2 = N3.frac (1344102633259557070238995359482765653681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2f82e5e5831ad546
  have hBridge2 : q11EdgeS000G014082P08AtanP1 = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1d1e522f7d8b6b15
  have hBridge3 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6054915797 : Int) * (6054915797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P08AtanDown ^ 2) = (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) := pow_two q11EdgeS000G014082P08AtanDown
  have hBridge10 : (q11EdgeS000G014082P08AtanDown ^ 2) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36662005308760145209 : Int) * (36662005308760145209 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1344102633259557070238995359482765653681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P08AtanP1 * (q11EdgeS000G014082P08AtanDown ^ 2)) = N3.frac (1344102633259557070238995359482765653681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1344102633259557070238995359482765653681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1344102633259557070238995359482765653681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P08AtanP1 * (q11EdgeS000G014082P08AtanDown ^ 2)) = q11EdgeS000G014082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P08AtanDown ^ 2) 1 q11EdgeS000G014082P08AtanP1 q11EdgeS000G014082P08AtanP2 q11EdgeS000G014082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ca365e44334f05f9 : q11EdgeS000G014082P08AtanP3 = N3.frac (49277497876080371827907513058348771337256968768463365364329) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanP3_exact : (q11EdgeS000G014082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G014082P08AtanP3 = N3.frac (49277497876080371827907513058348771337256968768463365364329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ca365e44334f05f9
  have hBridge2 : q11EdgeS000G014082P08AtanP2 = N3.frac (1344102633259557070238995359482765653681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2f82e5e5831ad546
  have hBridge3 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6054915797 : Int) * (6054915797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P08AtanDown ^ 2) = (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) := pow_two q11EdgeS000G014082P08AtanDown
  have hBridge10 : (q11EdgeS000G014082P08AtanDown ^ 2) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1344102633259557070238995359482765653681 : Int) * (36662005308760145209 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (49277497876080371827907513058348771337256968768463365364329 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P08AtanP2 * (q11EdgeS000G014082P08AtanDown ^ 2)) = N3.frac (49277497876080371827907513058348771337256968768463365364329) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49277497876080371827907513058348771337256968768463365364329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (49277497876080371827907513058348771337256968768463365364329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P08AtanP2 * (q11EdgeS000G014082P08AtanDown ^ 2)) = q11EdgeS000G014082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P08AtanDown ^ 2) 2 q11EdgeS000G014082P08AtanP2 q11EdgeS000G014082P08AtanP3 q11EdgeS000G014082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6352dce9b45a7a35 : q11EdgeS000G014082P08AtanP4 = N3.frac (1806611888735275372111369076622184437028202003132446532001783209332043228849761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanP4_exact : (q11EdgeS000G014082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G014082P08AtanP4 = N3.frac (1806611888735275372111369076622184437028202003132446532001783209332043228849761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6352dce9b45a7a35
  have hBridge2 : q11EdgeS000G014082P08AtanP3 = N3.frac (49277497876080371827907513058348771337256968768463365364329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ca365e44334f05f9
  have hBridge3 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6054915797 : Int) * (6054915797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P08AtanDown ^ 2) = (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) := pow_two q11EdgeS000G014082P08AtanDown
  have hBridge10 : (q11EdgeS000G014082P08AtanDown ^ 2) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49277497876080371827907513058348771337256968768463365364329 : Int) * (36662005308760145209 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1806611888735275372111369076622184437028202003132446532001783209332043228849761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P08AtanP3 * (q11EdgeS000G014082P08AtanDown ^ 2)) = N3.frac (1806611888735275372111369076622184437028202003132446532001783209332043228849761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1806611888735275372111369076622184437028202003132446532001783209332043228849761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1806611888735275372111369076622184437028202003132446532001783209332043228849761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P08AtanP3 * (q11EdgeS000G014082P08AtanDown ^ 2)) = q11EdgeS000G014082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P08AtanDown ^ 2) 3 q11EdgeS000G014082P08AtanP3 q11EdgeS000G014082P08AtanP4 q11EdgeS000G014082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8e6f4af05d47f7c2 : q11EdgeS000G014082P08AtanP5 = N3.frac (66234014655681858470933248897675733958908040987459337333840900109746464676605793267122424404945049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanP5_exact : (q11EdgeS000G014082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G014082P08AtanP5 = N3.frac (66234014655681858470933248897675733958908040987459337333840900109746464676605793267122424404945049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8e6f4af05d47f7c2
  have hBridge2 : q11EdgeS000G014082P08AtanP4 = N3.frac (1806611888735275372111369076622184437028202003132446532001783209332043228849761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6352dce9b45a7a35
  have hBridge3 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6054915797 : Int) * (6054915797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P08AtanDown ^ 2) = (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) := pow_two q11EdgeS000G014082P08AtanDown
  have hBridge10 : (q11EdgeS000G014082P08AtanDown ^ 2) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1806611888735275372111369076622184437028202003132446532001783209332043228849761 : Int) * (36662005308760145209 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (66234014655681858470933248897675733958908040987459337333840900109746464676605793267122424404945049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P08AtanP4 * (q11EdgeS000G014082P08AtanDown ^ 2)) = N3.frac (66234014655681858470933248897675733958908040987459337333840900109746464676605793267122424404945049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66234014655681858470933248897675733958908040987459337333840900109746464676605793267122424404945049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (66234014655681858470933248897675733958908040987459337333840900109746464676605793267122424404945049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P08AtanP4 * (q11EdgeS000G014082P08AtanDown ^ 2)) = q11EdgeS000G014082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P08AtanDown ^ 2) 4 q11EdgeS000G014082P08AtanP4 q11EdgeS000G014082P08AtanP5 q11EdgeS000G014082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_95d00028587aeb38 : q11EdgeS000G014082P08AtanP6 = N3.frac (2428271796927105556534011884145168882172655192970538336995630492207656664294627445511402613553571696014203746905620241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanP6_exact : (q11EdgeS000G014082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G014082P08AtanP6 = N3.frac (2428271796927105556534011884145168882172655192970538336995630492207656664294627445511402613553571696014203746905620241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_95d00028587aeb38
  have hBridge2 : q11EdgeS000G014082P08AtanP5 = N3.frac (66234014655681858470933248897675733958908040987459337333840900109746464676605793267122424404945049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8e6f4af05d47f7c2
  have hBridge3 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6054915797 : Int) * (6054915797 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36662005308760145209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P08AtanDown ^ 2) = (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanDown) := pow_two q11EdgeS000G014082P08AtanDown
  have hBridge10 : (q11EdgeS000G014082P08AtanDown ^ 2) = N3.frac (36662005308760145209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66234014655681858470933248897675733958908040987459337333840900109746464676605793267122424404945049 : Int) * (36662005308760145209 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2428271796927105556534011884145168882172655192970538336995630492207656664294627445511402613553571696014203746905620241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P08AtanP5 * (q11EdgeS000G014082P08AtanDown ^ 2)) = N3.frac (2428271796927105556534011884145168882172655192970538336995630492207656664294627445511402613553571696014203746905620241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2428271796927105556534011884145168882172655192970538336995630492207656664294627445511402613553571696014203746905620241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2428271796927105556534011884145168882172655192970538336995630492207656664294627445511402613553571696014203746905620241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P08AtanP5 * (q11EdgeS000G014082P08AtanDown ^ 2)) = q11EdgeS000G014082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P08AtanDown ^ 2) 5 q11EdgeS000G014082P08AtanP5 q11EdgeS000G014082P08AtanP6 q11EdgeS000G014082P08AtanP5_exact hBridge19
def q11EdgeS000G014082P08AtanSeries : QI := ⟨((7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549 : Rat) / (6435 * 2 ^ 494)), ((7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS000G014082P08AtanShifted : QI := ⟨((7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549 : Rat) / (6435 * 2 ^ 494)), ((7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS000G014082P08AtanPositive : QI := ⟨((9722636419542936426372678274144271672070016779206251039010527183972780420054126349249922287970757021797569069164648065325449845955202453804129361593071670593314903009 : Rat) / (122737884521484375 * 2 ^ 494)), ((9722636419548645907838477694971095244941984758139454002920867865330274167872670542639065223919665251600269809132115343637098524924057710809347177473696066953679711263 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS000G014082P08AtanValue : QI := ⟨((851446539559 : Rat) / 549755813888), ((106430817445 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_620a5e256bdafe52 : q11EdgeS000G014082P08AtanSeries.lo = N3.frac (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fad62ffebf73a434 : q11EdgeS000G014082P08AtanSeries.hi = N3.frac (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanSeries_exact : atser q11EdgeS000G014082P08AtanRatio = q11EdgeS000G014082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082P08AtanRatio q11EdgeS000G014082P08AtanDown q11EdgeS000G014082P08AtanUp q11EdgeS000G014082P08AtanH0 q11EdgeS000G014082P08AtanP6 q11EdgeS000G014082P08AtanSeries
    q11EdgeS000G014082P08AtanDown_exact q11EdgeS000G014082P08AtanUp_exact q11EdgeS000G014082P08AtanH0_exact q11EdgeS000G014082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P08AtanDown = N3.frac (6054915797) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G014082P08AtanUp = N3.frac (24219663189) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082P08AtanH0 = N3.frac (1218802464065598284800559213533714331257329251494228849045549422266991642515490012338378939493175046071071488952524059) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3bd48822d64c5fe2
  have hBridge7 : q11EdgeS000G014082P08AtanP6 = N3.frac (2428271796927105556534011884145168882172655192970538336995630492207656664294627445511402613553571696014203746905620241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_95d00028587aeb38
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (6054915797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6054915797 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (6054915797 : Int) * (1218802464065598284800559213533714331257329251494228849045549422266991642515490012338378939493175046071071488952524059 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (7379746293093315898895010976459183096415293756902592112419025569428631247934017292903375550109332760141933543174948907861660023 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanH0) = N3.frac (7379746293093315898895010976459183096415293756902592112419025569428631247934017292903375550109332760141933543174948907861660023) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6054915797 : Int) * (2428271796927105556534011884145168882172655192970538336995630492207656664294627445511402613553571696014203746905620241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (14702981262623507491744265125096316905900041609351395932268952587243025740989865582056748428432607567968484203515429865313847077 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanP6) = N3.frac (14702981262623507491744265125096316905900041609351395932268952587243025740989865582056748428432607567968484203515429865313847077) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14702981262623507491744265125096316905900041609351395932268952587243025740989865582056748428432607567968484203515429865313847077 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (14702981262623507491744265125096316905900041609351395932268952587243025740989865582056748428432607567968484203515429865313847077 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanP6) / (13 : Rat)) = N3.frac (14702981262623507491744265125096316905900041609351395932268952587243025740989865582056748428432607567968484203515429865313847077) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((7379746293093315898895010976459183096415293756902592112419025569428631247934017292903375550109332760141933543174948907861660023 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (14702981262623507491744265125096316905900041609351395932268952587243025740989865582056748428432607567968484203515429865313847077 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanH0) - ((q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanP6) / (13 : Rat))) = N3.frac (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((7379746293093315898895010976459183096415293756902592112419025569428631247934017292903375550109332760141933543174948907861660023 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (14702981262623507491744265125096316905900041609351395932268952587243025740989865582056748428432607567968484203515429865313847077 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (7248772241689759901389129430736477113081176667046462535077405670209622466772756436042578165997172686081262122906318790280775441604183257853614491504779 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanH0) + ((q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanP6) / (13 : Rat))) = N3.frac (7248772241689759901389129430736477113081176667046462535077405670209622466772756436042578165997172686081262122906318790280775441604183257853614491504779) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24219663189 : Int) * 274877906944 - (6054915797 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G014082P08AtanUp - q11EdgeS000G014082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((7248772241689759901389129430736477113081176667046462535077405670209622466772756436042578165997172686081262122906318790280775441604183257853614491504779 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanH0) + ((q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P08AtanUp - q11EdgeS000G014082P08AtanDown)) = N3.frac (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082P08AtanSeries.lo = N3.frac (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_620a5e256bdafe52
  have hBridge52 : q11EdgeS000G014082P08AtanSeries.hi = N3.frac (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fad62ffebf73a434
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanH0) - ((q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanP6) / (13 : Rat))) = q11EdgeS000G014082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanH0) + ((q11EdgeS000G014082P08AtanDown * q11EdgeS000G014082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P08AtanUp - q11EdgeS000G014082P08AtanDown)) = q11EdgeS000G014082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ddec34a1ad5cb573 : q11EdgeS000G014082P08AtanShifted.lo = N3.frac (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a45ca5775365827 : q11EdgeS000G014082P08AtanShifted.hi = N3.frac (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanShifted_exact : atanS q11EdgeS000G014082P08AtanReduced = q11EdgeS000G014082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082P08AtanReduced q11EdgeS000G014082P08AtanRatio q11EdgeS000G014082P08AtanIndex q11EdgeS000G014082P08AtanSeries q11EdgeS000G014082P08AtanShifted
    q11EdgeS000G014082P08AtanIndex_exact q11EdgeS000G014082P08AtanRatio_exact q11EdgeS000G014082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P08AtanSeries.lo = N3.frac (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_620a5e256bdafe52
  have hBridge5 : q11EdgeS000G014082P08AtanSeries.hi = N3.frac (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fad62ffebf73a434
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082P08AtanSeries.lo) = N3.frac (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082P08AtanSeries.hi) = N3.frac (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082P08AtanShifted.lo = N3.frac (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ddec34a1ad5cb573
  have hBridge17 : q11EdgeS000G014082P08AtanShifted.hi = N3.frac (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9a45ca5775365827
  have hInt18 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082P08AtanSeries.lo) = q11EdgeS000G014082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082P08AtanSeries.hi) = q11EdgeS000G014082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_45e707c765a353e7 : q11EdgeS000G014082P08AtanPositive.lo = N3.frac (9722636419542936426372678274144271672070016779206251039010527183972780420054126349249922287970757021797569069164648065325449845955202453804129361593071670593314903009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9338baec2343226a : q11EdgeS000G014082P08AtanPositive.hi = N3.frac (9722636419548645907838477694971095244941984758139454002920867865330274167872670542639065223919665251600269809132115343637098524924057710809347177473696066953679711263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P08AtanPositive_exact : atanP q11EdgeS000G014082P08AtanMagnitude = q11EdgeS000G014082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082P08AtanMagnitude q11EdgeS000G014082P08AtanReduced q11EdgeS000G014082P08AtanShifted q11EdgeS000G014082P08AtanPositive
    q11EdgeS000G014082P08AtanReduced_exact q11EdgeS000G014082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P08AtanMagnitude = N3.frac (5781134012300060804239) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (1 : Int) * 127344827550000000000 < (5781134012300060804239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5653789184750060804238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082P08AtanShifted.lo = N3.frac (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ddec34a1ad5cb573
  have hBridge24 : q11EdgeS000G014082P08AtanShifted.hi = N3.frac (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9a45ca5775365827
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (7248772241989101161603032172540310630121772454474666193062870740155951390403310920459199966739831208407218509746863227179100104324330148188343151431819 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9722636419542936426372678274144271672070016779206251039010527183972780420054126349249922287970757021797569069164648065325449845955202453804129361593071670593314903009 : Int) * 100000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P08AtanShifted.hi) = N3.frac (9722636419542936426372678274144271672070016779206251039010527183972780420054126349249922287970757021797569069164648065325449845955202453804129361593071670593314903009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (7248772241689759901374573479286479840664349844572617181340564629016364584799810172981207570513592719155025941962170508788486642242702982286953782898549 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9722636419548645907838477694971095244941984758139454002920867865330274167872670542639065223919665251600269809132115343637098524924057710809347177473696066953679711263 : Int) * 200000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P08AtanShifted.lo) = N3.frac (9722636419548645907838477694971095244941984758139454002920867865330274167872670542639065223919665251600269809132115343637098524924057710809347177473696066953679711263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082P08AtanPositive.lo = N3.frac (9722636419542936426372678274144271672070016779206251039010527183972780420054126349249922287970757021797569069164648065325449845955202453804129361593071670593314903009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45e707c765a353e7
  have hBridge46 : q11EdgeS000G014082P08AtanPositive.hi = N3.frac (9722636419548645907838477694971095244941984758139454002920867865330274167872670542639065223919665251600269809132115343637098524924057710809347177473696066953679711263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9338baec2343226a
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9722636419542936426372678274144271672070016779206251039010527183972780420054126349249922287970757021797569069164648065325449845955202453804129361593071670593314903009 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9722636419542936426372678274144271672070016779206251039010527183972780420054126349249922287970757021797569069164648065325449845955202453804129361593071670593314903009 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P08AtanShifted.hi) = q11EdgeS000G014082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9722636419548645907838477694971095244941984758139454002920867865330274167872670542639065223919665251600269809132115343637098524924057710809347177473696066953679711263 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9722636419548645907838477694971095244941984758139454002920867865330274167872670542639065223919665251600269809132115343637098524924057710809347177473696066953679711263 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P08AtanShifted.lo) = q11EdgeS000G014082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082P08AtanValue_exact : atanI q11EdgeS000G014082P08AtanArgument = q11EdgeS000G014082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082P08AtanArgument q11EdgeS000G014082P08AtanMagnitude q11EdgeS000G014082P08AtanPositive q11EdgeS000G014082P08AtanValue
    q11EdgeS000G014082P08AtanMagnitude_exact q11EdgeS000G014082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P08AtanArgument = N3.frac (5781134012300060804239) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (0 : Int) * 127344827550000000000 ≤ (5781134012300060804239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781134012300060804239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P08AtanPositive.lo = N3.frac (9722636419542936426372678274144271672070016779206251039010527183972780420054126349249922287970757021797569069164648065325449845955202453804129361593071670593314903009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45e707c765a353e7
  have hBridge10 : q11EdgeS000G014082P08AtanPositive.hi = N3.frac (9722636419548645907838477694971095244941984758139454002920867865330274167872670542639065223919665251600269809132115343637098524924057710809347177473696066953679711263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9338baec2343226a
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1702893079118 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9722636419542936426372678274144271672070016779206251039010527183972780420054126349249922287970757021797569069164648065325449845955202453804129361593071670593314903009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4559166691507528373501054037073051489436699175122608826131680393685543591926991362497590661695141422059216535503372670884527846077647196837453563487340711185150377984 rfl
  have hInt13 : (9722636419542936426372678274144271672070016779206251039010527183972780420054126349249922287970757021797569069164648065325449845955202453804129361593071670593314903009 : Int) * 1099511627776 < ((1702893079118 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1718474533893537254292876642214143878529622402392731597549155554811102389105881064213087392434099463694997933798580959844287067514921589395664337312659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS000G014082P08AtanPositive.lo) = N3.frac (1702893079118) 1099511627776 := root129_rdn_cert (1702893079118 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1702893079120 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9722636419548645907838477694971095244941984758139454002920867865330274167872670542639065223919665251600269809132115343637098524924057710809347177473696066953679711263 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4559166726324486412125945769811523878865244420053733080541732484899272762783606646502707527976066458934650526658679075441813769626946074945128604129460923726810841087 rfl
  have hInt17 : (9722636419548645907838477694971095244941984758139454002920867865330274167872670542639065223919665251600269809132115343637098524924057710809347177473696066953679711263 : Int) * 1099511627776 ≤ (1702893079120 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1718474499076579215667984909475671489101077157461607343139103463597373218249265780207970526153174426819563942643274555287001143965622711287989296670539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS000G014082P08AtanPositive.hi) = N3.frac (1702893079120) 1099511627776 := root129_rup_cert (1702893079120 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082P08AtanValue.lo = N3.frac (851446539559) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G014082P08AtanValue.hi = N3.frac (106430817445) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702893079118 : Int) * 549755813888 = (851446539559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082P08AtanPositive.lo) = q11EdgeS000G014082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702893079120 : Int) * 68719476736 = (106430817445 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082P08AtanPositive.hi) = q11EdgeS000G014082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082P08 : EV := ⟨⟨((-1043091577371 : Rat) / 1099511627776), ((-260772893847 : Rat) / 274877906944)⟩, ⟨((159737938719 : Rat) / 1099511627776), ((79868970217 : Rat) / 549755813888)⟩, ⟨((851446539559 : Rat) / 549755813888), ((106430817445 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G014082P08AtU_exact : edge q11EdgeS000G014082P08U q11EdgeS000G014082Y = q11EdgeS000G014082P08 := by
  refine q11Edge082_exact q11EdgeS000G014082P08U q11EdgeS000G014082Y q11EdgeS000G014082P08LogArgument q11EdgeS000G014082P08AtanArgument q11EdgeS000G014082P08LogValue q11EdgeS000G014082P08AtanValue q11EdgeS000G014082P08
    q11EdgeS000G014082P08LogArgument_exact q11EdgeS000G014082P08AtanArgument_exact q11EdgeS000G014082P08LogValue_exact q11EdgeS000G014082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P08U = N3.frac (5781134012300060804239) (5000618474289343805000) := rfl
  have hBridge5 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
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
  have hInt17 : 0 < (5000618474289343805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000618474289343804999 rfl
  have hInt18 : (0 : Int) * 5000618474289343805000 ≤ (5781134012300060804239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781134012300060804239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082P08LogValue.lo = N3.frac (159737938719) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G014082P08LogValue.hi = N3.frac (79868970217) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159737938719 : Int) * (1099511627776 : Int) = (159737938719 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.lo) = N3.frac (159737938719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79868970217 : Int) * (549755813888 : Int) = (79868970217 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.hi) = N3.frac (79868970217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082P08AtanValue.lo = N3.frac (851446539559) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G014082P08AtanValue.hi = N3.frac (106430817445) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159737938719 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939773689057 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.lo) - (1 : Rat)) = N3.frac (-939773689057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5498238158552614011846451527680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5781134012300060804239 : Int) * (-939773689057 : Int) * (5498238158552614011846451527680000 : Int) = (-5432957637672124155625095333512623 : Int) * 5000618474289343805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5432957637672124155625095333512623) (5498238158552614011846451527680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (851446539559 : Int) * (4295498561369229696755040256 : Int) = (169417676169039231328828125 : Int) * 1000123694857868761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082P08AtanValue.lo) = N3.frac (169417676169039231328828125) (4295498561369229696755040256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5498238158552614011846451527680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5498238158552614011846451527680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5432957637672124155625095333512623 : Int) * 4295498561369229696755040256 + (169417676169039231328828125 : Int) * 5498238158552614011846451527680000) * (5498238158552614011846451527680000 : Int) = (-5216103012175753939524195333512623 : Int) * 5498238158552614011846451527680000 * 4295498561369229696755040256 := rfl
  have hBridge57 : ((q11EdgeS000G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P08AtanValue.lo)) = N3.frac (-5216103012175753939524195333512623) (5498238158552614011846451527680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79868970217 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-469886843671 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.hi) - (1 : Rat)) = N3.frac (-469886843671) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749119079276307005923225763840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5781134012300060804239 : Int) * (-469886843671 : Int) * (2749119079276307005923225763840000 : Int) = (-2716478813878739662265245527121369 : Int) * 5000618474289343805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2716478813878739662265245527121369) (2749119079276307005923225763840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536937320171153712094380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (106430817445 : Int) * (536937320171153712094380032 : Int) = (21177209521154775952734375 : Int) * 1000123694857868761 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082P08AtanValue.hi) = N3.frac (21177209521154775952734375) (536937320171153712094380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749119079276307005923225763840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536937320171153712094380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749119079276307005923225763840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2716478813878739662265245527121369 : Int) * 536937320171153712094380032 + (21177209521154775952734375 : Int) * 2749119079276307005923225763840000) * (2749119079276307005923225763840000 : Int) = (-2608051501130427209387245527121369 : Int) * 2749119079276307005923225763840000 * 536937320171153712094380032 := rfl
  have hBridge77 : ((q11EdgeS000G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P08AtanValue.hi)) = N3.frac (-2608051501130427209387245527121369) (2749119079276307005923225763840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5498238158552614011846451527680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1043091577371 : Int) * 5498238158552614011846451527680000 ≤ (-5216103012175753939524195333512623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1408582465938930169776549555863552 rfl
  have hInt80 : (-5216103012175753939524195333512623 : Int) * 1099511627776 < ((-1043091577371 : Int)+1) * 5498238158552614011846451527680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4089655692613683842069901971816447 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P08AtanValue.lo))) = N3.frac (-1043091577371) 1099511627776 := root129_rdn_cert (-1043091577371 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749119079276307005923225763840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1043091575388 : Int)-1) * 2749119079276307005923225763840000 < (-2608051501130427209387245527121369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2723931754823799330386885430214655 rfl
  have hInt84 : (-2608051501130427209387245527121369 : Int) * 1099511627776 ≤ (-1043091575388 : Int) * 2749119079276307005923225763840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25187324452507675536340333625344 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P08AtanValue.hi))) = N3.frac (-1043091575388) 1099511627776 := root129_rup_cert (-1043091575388 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082P08.g.lo = N3.frac (-1043091577371) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1043091577371 : Int) * 1099511627776 = (-1043091577371 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P08AtanValue.lo))) = q11EdgeS000G014082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082P08.g.hi = N3.frac (-260772893847) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1043091575388 : Int) * 274877906944 = (-260772893847 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P08AtanValue.hi))) = q11EdgeS000G014082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082P08.l.lo = N3.frac (159737938719) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159737938719 : Int) * 1099511627776 = (159737938719 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.lo) = q11EdgeS000G014082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082P08.l.hi = N3.frac (79868970217) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79868970217 : Int) * 549755813888 = (79868970217 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P08LogValue.hi) = q11EdgeS000G014082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082P08.a.lo = N3.frac (851446539559) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (851446539559 : Int) * 549755813888 = (851446539559 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G014082P08AtanValue.lo = q11EdgeS000G014082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082P08.a.hi = N3.frac (106430817445) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106430817445 : Int) * 68719476736 = (106430817445 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G014082P08AtanValue.hi = q11EdgeS000G014082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082P08_exact : edge (q11EdgeS000G014082X - pinnedEdge 8) q11EdgeS000G014082Y = q11EdgeS000G014082P08 := by
  rw [q11EdgeS000G014082P08U_exact]
  exact q11EdgeS000G014082P08AtU_exact

end Li2Lean.P0.Q11Data
end
