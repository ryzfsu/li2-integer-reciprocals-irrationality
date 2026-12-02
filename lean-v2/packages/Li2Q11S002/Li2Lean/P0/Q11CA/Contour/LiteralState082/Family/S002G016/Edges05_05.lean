/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G016.Coordinates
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
def q11EdgeS002G016082P05U : Rat := ((59600125728285451933 : Rat) / 39277274455437522500)
def q11EdgeS002G016082P05LogArgument : Rat := ((3596171030646180024607923372254053436489 : Rat) / 1542704288647764929650666900938006250000)
def q11EdgeS002G016082P05AtanArgument : Rat := ((4584625056021957841 : Rat) / 510227028125000000)
theorem q11EdgeS002G016082P05U_exact : q11EdgeS002G016082X - pinnedEdge 5 = q11EdgeS002G016082P05U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 32 - (28 : Int) * 78554548910875045000) * (39277274455437522500 : Int) = (59600125728285451933 : Int) * 78554548910875045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G016082X - pinnedEdge 5) = N3.frac (59600125728285451933) (39277274455437522500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082P05U = N3.frac (59600125728285451933) (39277274455437522500) := rfl
  have hInt9 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (59600125728285451933 : Int) * 39277274455437522500 = (59600125728285451933 : Int) * 39277274455437522500 := rfl
  have hBridge12 : (q11EdgeS002G016082X - pinnedEdge 5) = q11EdgeS002G016082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082P05LogArgument_exact : q11EdgeS002G016082P05U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082P05LogArgument := by
  have hBridge1 : q11EdgeS002G016082P05U = N3.frac (59600125728285451933) (39277274455437522500) := rfl
  have hInt2 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59600125728285451933 : Int) * (59600125728285451933 : Int) * (1542704288647764929650666900938006250000 : Int) = (3552174986827433472176282747254053436489 : Int) * 39277274455437522500 * 39277274455437522500 := rfl
  have hBridge6 : (q11EdgeS002G016082P05U * q11EdgeS002G016082P05U) = N3.frac (3552174986827433472176282747254053436489) (1542704288647764929650666900938006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05U ^ 2) = (q11EdgeS002G016082P05U * q11EdgeS002G016082P05U) := pow_two q11EdgeS002G016082P05U
  have hBridge8 : (q11EdgeS002G016082P05U ^ 2) = N3.frac (3552174986827433472176282747254053436489) (1542704288647764929650666900938006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt10 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2653180546250000 : Int) * (2653180546250000 : Int) * (246832686183642388744106704150081 : Int) = (7039367010999448389062500000000 : Int) * 15710909782175009 * 15710909782175009 := rfl
  have hBridge14 : (q11EdgeS002G016082Y * q11EdgeS002G016082Y) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G016082Y ^ 2) = (q11EdgeS002G016082Y * q11EdgeS002G016082Y) := pow_two q11EdgeS002G016082Y
  have hBridge16 : (q11EdgeS002G016082Y ^ 2) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := hBridge15.trans hBridge14
  have hInt17 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3552174986827433472176282747254053436489 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 1542704288647764929650666900938006250000) * (1542704288647764929650666900938006250000 : Int) = (3596171030646180024607923372254053436489 : Int) * 1542704288647764929650666900938006250000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082P05U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (3596171030646180024607923372254053436489) (1542704288647764929650666900938006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082P05LogArgument = N3.frac (3596171030646180024607923372254053436489) (1542704288647764929650666900938006250000) := rfl
  have hInt23 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3596171030646180024607923372254053436489 : Int) * 1542704288647764929650666900938006250000 = (3596171030646180024607923372254053436489 : Int) * 1542704288647764929650666900938006250000 := rfl
  have hBridge26 : ((q11EdgeS002G016082P05U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082P05AtanArgument_exact : q11EdgeS002G016082P05U / q11EdgeS002G016082Y = q11EdgeS002G016082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G016082P05U = N3.frac (59600125728285451933) (39277274455437522500) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (510227028125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59600125728285451933 : Int) * 15710909782175009 * (510227028125000000 : Int) = (4584625056021957841 : Int) * 39277274455437522500 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082P05U / q11EdgeS002G016082Y) = N3.frac (4584625056021957841) (510227028125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082P05AtanArgument = N3.frac (4584625056021957841) (510227028125000000) := rfl
  have hInt10 : (510227028125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (510227028125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584625056021957841 : Int) * 510227028125000000 = (4584625056021957841 : Int) * 510227028125000000 := rfl
  have hBridge13 : (q11EdgeS002G016082P05U / q11EdgeS002G016082Y) = q11EdgeS002G016082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082P05LogK : Int := 1
def q11EdgeS002G016082P05LogDown : Rat := ((320381544665 : Rat) / 274877906944)
def q11EdgeS002G016082P05LogUp : Rat := ((1281526178661 : Rat) / 1099511627776)
def q11EdgeS002G016082P05LogY : Rat := ((45503637721 : Rat) / 595259451609)
theorem q11EdgeS002G016082P05LogK_exact : logRed q11EdgeS002G016082P05LogArgument = q11EdgeS002G016082P05LogK := by
  have hBridge1 : q11EdgeS002G016082P05LogArgument = N3.frac (3596171030646180024607923372254053436489) (1542704288647764929650666900938006250000) := rfl
  have hInt2 : (1542704288647764929650666900938006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-539691499035452434489517754247050315591 : Int) * 3596171030646180024607923372254053436489 + (1258065430036825170993400541271082648564 : Int) * 1542704288647764929650666900938006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082P05LogArgument.num = (3596171030646180024607923372254053436489 : Int) ∧ q11EdgeS002G016082P05LogArgument.den = (1542704288647764929650666900938006250000 : Nat) := N3.canonical hInt2 (-539691499035452434489517754247050315591) (1258065430036825170993400541271082648564) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3596171030646180024607923372254053436489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3596171030646180024607923372254053436489 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3596171030646180024607923372254053436489 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1542704288647764929650666900938006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1542704288647764929650666900938006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1542704288647764929650666900938006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3085408577295529859301333801876012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3596171030646180024607923372254053436489 : Int) * 1 * (3085408577295529859301333801876012500000 : Int) = (3596171030646180024607923372254053436489 : Int) * 1542704288647764929650666900938006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082P05LogArgument / pow2z (1 : Int)) = N3.frac (3596171030646180024607923372254053436489) (3085408577295529859301333801876012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3085408577295529859301333801876012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3085408577295529859301333801876012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3596171030646180024607923372254053436489 : Int) * 3 ≤ (4 : Int) * 3085408577295529859301333801876012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1553121217243579363381565090741889690533 rfl
  have hBridge42 : (q11EdgeS002G016082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3085408577295529859301333801876012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3085408577295529859301333801876012499999 rfl
  have hInt45 : (2 : Int) * 3085408577295529859301333801876012500000 ≤ (3596171030646180024607923372254053436489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4617695937347480355221102513010135309467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G016082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G016082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3596171030646180024607923372254053436489 : Int) - (Nat.log2 1542704288647764929650666900938006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G016082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G016082P05LogDown_exact : rdn (q11EdgeS002G016082P05LogArgument / pow2z q11EdgeS002G016082P05LogK) = q11EdgeS002G016082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G016082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P05LogArgument = N3.frac (3596171030646180024607923372254053436489) (1542704288647764929650666900938006250000) := rfl
  have hInt10 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3085408577295529859301333801876012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3596171030646180024607923372254053436489 : Int) * 1 * (3085408577295529859301333801876012500000 : Int) = (3596171030646180024607923372254053436489 : Int) * 1542704288647764929650666900938006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P05LogArgument / pow2z q11EdgeS002G016082P05LogK) = N3.frac (3596171030646180024607923372254053436489) (3085408577295529859301333801876012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3085408577295529859301333801876012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1281526178660 : Int) * 3085408577295529859301333801876012500000 ≤ (3596171030646180024607923372254053436489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349361882627798654873649924713774318464 rfl
  have hInt18 : (3596171030646180024607923372254053436489 : Int) * 1099511627776 < ((1281526178660 : Int)+1) * 3085408577295529859301333801876012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2736046694667731204427683877162238181535 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082P05LogArgument / pow2z q11EdgeS002G016082P05LogK)) = N3.frac (1281526178660) 1099511627776 := root129_rdn_cert (1281526178660 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P05LogDown = N3.frac (320381544665) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281526178660 : Int) * 274877906944 = (320381544665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082P05LogArgument / pow2z q11EdgeS002G016082P05LogK)) = q11EdgeS002G016082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P05LogUp_exact : rup (q11EdgeS002G016082P05LogArgument / pow2z q11EdgeS002G016082P05LogK) = q11EdgeS002G016082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G016082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P05LogArgument = N3.frac (3596171030646180024607923372254053436489) (1542704288647764929650666900938006250000) := rfl
  have hInt10 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3085408577295529859301333801876012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3596171030646180024607923372254053436489 : Int) * 1 * (3085408577295529859301333801876012500000 : Int) = (3596171030646180024607923372254053436489 : Int) * 1542704288647764929650666900938006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P05LogArgument / pow2z q11EdgeS002G016082P05LogK) = N3.frac (3596171030646180024607923372254053436489) (3085408577295529859301333801876012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3085408577295529859301333801876012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1281526178661 : Int)-1) * 3085408577295529859301333801876012500000 < (3596171030646180024607923372254053436489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349361882627798654873649924713774318463 rfl
  have hInt18 : (3596171030646180024607923372254053436489 : Int) * 1099511627776 ≤ (1281526178661 : Int) * 3085408577295529859301333801876012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2736046694667731204427683877162238181536 rfl
  have hBridge19 : (rup (q11EdgeS002G016082P05LogArgument / pow2z q11EdgeS002G016082P05LogK)) = N3.frac (1281526178661) 1099511627776 := root129_rup_cert (1281526178661 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P05LogUp = N3.frac (1281526178661) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281526178661 : Int) * 1099511627776 = (1281526178661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082P05LogArgument / pow2z q11EdgeS002G016082P05LogK)) = q11EdgeS002G016082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P05LogY_exact : logCoordinate q11EdgeS002G016082P05LogDown = q11EdgeS002G016082P05LogY := by
  have hBridge1 : q11EdgeS002G016082P05LogDown = N3.frac (320381544665) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((320381544665 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (45503637721 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082P05LogDown - (1 : Rat)) = N3.frac (45503637721) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((320381544665 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (595259451609 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082P05LogDown + (1 : Rat)) = N3.frac (595259451609) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45503637721 : Int) * 274877906944 * (595259451609 : Int) = (45503637721 : Int) * 274877906944 * (595259451609 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082P05LogDown - (1 : Rat)) / (q11EdgeS002G016082P05LogDown + (1 : Rat))) = N3.frac (45503637721) (595259451609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082P05LogDown = ((q11EdgeS002G016082P05LogDown - (1 : Rat)) / (q11EdgeS002G016082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082P05LogDown = N3.frac (45503637721) (595259451609) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt23 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45503637721 : Int) * 595259451609 = (45503637721 : Int) * 595259451609 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082P05LogDown = q11EdgeS002G016082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082P05LogH0 : Rat := ((718208548272572290911416685230063236897066962787578255681558769157477438344916887155299041703358731638710940144847532484 : Rat) / 716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795)
def q11EdgeS002G016082P05LogH1 : Rat := ((676698200527552476923911669316732754290570520121655433797957700482238297267679386810072924434329 : Rat) / 2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195)
def q11EdgeS002G016082P05LogH2 : Rat := ((1146633121884298879699974676005815129221540046835719030915690538567951904 : Rat) / 5709226517652254021404277098539655091730234514930082262868564108073069595)
def q11EdgeS002G016082P05LogH3 : Rat := ((462461333108210314015142035437829620433186860317 : Rat) / 3222512941365816336310986915358325546180193158799)
def q11EdgeS002G016082P05LogH4 : Rat := ((145048414497811765416380 : Rat) / 1299223987342773846525897)
def q11EdgeS002G016082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P05LogP1 : Rat := ((2070581045844014073841 : Rat) / 354333814729847412688881)
def q11EdgeS002G016082P05LogP2 : Rat := ((4287305867408491111729169644531681000493281 : Rat) / 125552452261005831284843646052921774526501032161)
def q11EdgeS002G016082P05LogP3 : Rat := ((8877214266791851458951258612042062151161401218272837827358362321 : Rat) / 44487479358329252114838522845763546169326502713740900749625174868101841)
def q11EdgeS002G016082P05LogP4 : Rat := ((18380991600715274369034508052439693799510678314443895835435565748609464270965326144961 : Rat) / 15763418268752148276344904361821167279348025309979062807716731048038811558785684094598356329921)
def q11EdgeS002G016082P05LogP5 : Rat := ((38059332812259071152654089694004361950119785615679715929362369474423017801210026988265148877508761324065201 : Rat) / 5585512128349115758032211171316168112642833848780378441167081731825005870205700346677614341031964640311670321364308401)
def q11EdgeS002G016082P05LogP6 : Rat := ((78804933138532788892537081431993543843363298217234566089749670577837667820515453253180791877495892224227045479009056487112507041 : Rat) / 1979135819657771285489021668163359995749498532083400711905973267535344253056953770135181492422285412570658740551045370026063972291474347589281)
theorem q11EdgeS002G016082P05LogH6_exact : hsum (q11EdgeS002G016082P05LogY ^ 2) 6 0 = q11EdgeS002G016082P05LogH6 := by
  have hBridge1 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt2 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge6 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge8 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082P05LogH5_exact : hsum (q11EdgeS002G016082P05LogY ^ 2) 5 1 = q11EdgeS002G016082P05LogH5 := by
  have hBridge1 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt2 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge6 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge8 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2070581045844014073841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 354333814729847412688881 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH6)) = q11EdgeS002G016082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P05LogY ^ 2) 5 0 q11EdgeS002G016082P05LogH6 q11EdgeS002G016082P05LogH5 q11EdgeS002G016082P05LogH6_exact hBridge32
theorem q11EdgeS002G016082P05LogH4_exact : hsum (q11EdgeS002G016082P05LogY ^ 2) 4 2 = q11EdgeS002G016082P05LogH4 := by
  have hBridge1 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt2 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge6 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge8 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P05LogH4 = N3.frac (145048414497811765416380) (1299223987342773846525897) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3897671962028321539577691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2070581045844014073841 : Int) * (1 : Int) * (3897671962028321539577691 : Int) = (2070581045844014073841 : Int) * 354333814729847412688881 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH5) = N3.frac (2070581045844014073841) (3897671962028321539577691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3897671962028321539577691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1299223987342773846525897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3897671962028321539577691 + (2070581045844014073841 : Int) * 9) * (1299223987342773846525897 : Int) = (145048414497811765416380 : Int) * 9 * 3897671962028321539577691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH5)) = N3.frac (145048414497811765416380) (1299223987342773846525897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1299223987342773846525897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1299223987342773846525897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145048414497811765416380 : Int) * 1299223987342773846525897 = (145048414497811765416380 : Int) * 1299223987342773846525897 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH5)) = q11EdgeS002G016082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P05LogY ^ 2) 4 1 q11EdgeS002G016082P05LogH5 q11EdgeS002G016082P05LogH4 q11EdgeS002G016082P05LogH5_exact hBridge32
theorem q11EdgeS002G016082P05LogH3_exact : hsum (q11EdgeS002G016082P05LogY ^ 2) 3 3 = q11EdgeS002G016082P05LogH3 := by
  have hBridge1 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt2 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge6 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge8 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P05LogH3 = N3.frac (462461333108210314015142035437829620433186860317) (3222512941365816336310986915358325546180193158799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P05LogH4 = N3.frac (145048414497811765416380) (1299223987342773846525897) := rfl
  have hInt19 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1299223987342773846525897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (460358991623688048044426702194046506597170451257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2070581045844014073841 : Int) * (145048414497811765416380 : Int) * (460358991623688048044426702194046506597170451257 : Int) = (300334497788895138673619034826159119430915580 : Int) * 354333814729847412688881 * 1299223987342773846525897 := rfl
  have hBridge23 : ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH4) = N3.frac (300334497788895138673619034826159119430915580) (460358991623688048044426702194046506597170451257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (460358991623688048044426702194046506597170451257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3222512941365816336310986915358325546180193158799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 460358991623688048044426702194046506597170451257 + (300334497788895138673619034826159119430915580 : Int) * 7) * (3222512941365816336310986915358325546180193158799 : Int) = (462461333108210314015142035437829620433186860317 : Int) * 7 * 460358991623688048044426702194046506597170451257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH4)) = N3.frac (462461333108210314015142035437829620433186860317) (3222512941365816336310986915358325546180193158799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3222512941365816336310986915358325546180193158799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3222512941365816336310986915358325546180193158799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (462461333108210314015142035437829620433186860317 : Int) * 3222512941365816336310986915358325546180193158799 = (462461333108210314015142035437829620433186860317 : Int) * 3222512941365816336310986915358325546180193158799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH4)) = q11EdgeS002G016082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P05LogY ^ 2) 3 2 q11EdgeS002G016082P05LogH4 q11EdgeS002G016082P05LogH3 q11EdgeS002G016082P05LogH4_exact hBridge32
theorem q11EdgeS002G016082P05LogH2_exact : hsum (q11EdgeS002G016082P05LogY ^ 2) 2 4 = q11EdgeS002G016082P05LogH2 := by
  have hBridge1 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt2 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge6 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge8 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P05LogH2 = N3.frac (1146633121884298879699974676005815129221540046835719030915690538567951904) (5709226517652254021404277098539655091730234514930082262868564108073069595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P05LogH3 = N3.frac (462461333108210314015142035437829620433186860317) (3222512941365816336310986915358325546180193158799) := rfl
  have hInt19 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3222512941365816336310986915358325546180193158799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1141845303530450804280855419707931018346046902986016452573712821614613919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2070581045844014073841 : Int) * (462461333108210314015142035437829620433186860317 : Int) * (1141845303530450804280855419707931018346046902986016452573712821614613919 : Int) = (957563670769615083823851259576822175098628769940515668395543390667597 : Int) * 354333814729847412688881 * 3222512941365816336310986915358325546180193158799 := rfl
  have hBridge23 : ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH3) = N3.frac (957563670769615083823851259576822175098628769940515668395543390667597) (1141845303530450804280855419707931018346046902986016452573712821614613919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1141845303530450804280855419707931018346046902986016452573712821614613919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5709226517652254021404277098539655091730234514930082262868564108073069595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1141845303530450804280855419707931018346046902986016452573712821614613919 + (957563670769615083823851259576822175098628769940515668395543390667597 : Int) * 5) * (5709226517652254021404277098539655091730234514930082262868564108073069595 : Int) = (1146633121884298879699974676005815129221540046835719030915690538567951904 : Int) * 5 * 1141845303530450804280855419707931018346046902986016452573712821614613919 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH3)) = N3.frac (1146633121884298879699974676005815129221540046835719030915690538567951904) (5709226517652254021404277098539655091730234514930082262868564108073069595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5709226517652254021404277098539655091730234514930082262868564108073069595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5709226517652254021404277098539655091730234514930082262868564108073069595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1146633121884298879699974676005815129221540046835719030915690538567951904 : Int) * 5709226517652254021404277098539655091730234514930082262868564108073069595 = (1146633121884298879699974676005815129221540046835719030915690538567951904 : Int) * 5709226517652254021404277098539655091730234514930082262868564108073069595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH3)) = q11EdgeS002G016082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P05LogY ^ 2) 2 3 q11EdgeS002G016082P05LogH3 q11EdgeS002G016082P05LogH2 q11EdgeS002G016082P05LogH3_exact hBridge32
theorem q11EdgeS002G016082P05LogH1_exact : hsum (q11EdgeS002G016082P05LogY ^ 2) 1 5 = q11EdgeS002G016082P05LogH1 := by
  have hBridge1 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt2 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge6 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge8 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P05LogH1 = N3.frac (676698200527552476923911669316732754290570520121655433797957700482238297267679386810072924434329) (2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P05LogH2 = N3.frac (1146633121884298879699974676005815129221540046835719030915690538567951904) (5709226517652254021404277098539655091730234514930082262868564108073069595) := rfl
  have hInt19 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5709226517652254021404277098539655091730234514930082262868564108073069595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2070581045844014073841 : Int) * (1146633121884298879699974676005815129221540046835719030915690538567951904 : Int) * (2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195 : Int) = (2374196808710578435824093838827265118460548528106635912297538982800247252958456096698792543264 : Int) * 354333814729847412688881 * 5709226517652254021404277098539655091730234514930082262868564108073069595 := rfl
  have hBridge23 : ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH2) = N3.frac (2374196808710578435824093838827265118460548528106635912297538982800247252958456096698792543264) (2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195 + (2374196808710578435824093838827265118460548528106635912297538982800247252958456096698792543264 : Int) * 3) * (2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195 : Int) = (676698200527552476923911669316732754290570520121655433797957700482238297267679386810072924434329 : Int) * 3 * 2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH2)) = N3.frac (676698200527552476923911669316732754290570520121655433797957700482238297267679386810072924434329) (2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (676698200527552476923911669316732754290570520121655433797957700482238297267679386810072924434329 : Int) * 2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195 = (676698200527552476923911669316732754290570520121655433797957700482238297267679386810072924434329 : Int) * 2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH2)) = q11EdgeS002G016082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P05LogY ^ 2) 1 4 q11EdgeS002G016082P05LogH2 q11EdgeS002G016082P05LogH1 q11EdgeS002G016082P05LogH2_exact hBridge32
theorem q11EdgeS002G016082P05LogH0_exact : hsum (q11EdgeS002G016082P05LogY ^ 2) 0 6 = q11EdgeS002G016082P05LogH0 := by
  have hBridge1 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt2 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge6 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge8 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P05LogH0 = N3.frac (718208548272572290911416685230063236897066962787578255681558769157477438344916887155299041703358731638710940144847532484) (716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P05LogH1 = N3.frac (676698200527552476923911669316732754290570520121655433797957700482238297267679386810072924434329) (2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195) := rfl
  have hInt19 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2070581045844014073841 : Int) * (676698200527552476923911669316732754290570520121655433797957700482238297267679386810072924434329 : Int) * (716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795 : Int) = (1401158467769101963949584911154995774569952194096355731783280239935018335185342665005201270923269465379915569761287689 : Int) * 354333814729847412688881 * 2022972011156525695464262726433716467516329914780646393656980484498314150044162792140122395673195 := rfl
  have hBridge23 : ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH1) = N3.frac (1401158467769101963949584911154995774569952194096355731783280239935018335185342665005201270923269465379915569761287689) (716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795 + (1401158467769101963949584911154995774569952194096355731783280239935018335185342665005201270923269465379915569761287689 : Int) * 1) * (716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795 : Int) = (718208548272572290911416685230063236897066962787578255681558769157477438344916887155299041703358731638710940144847532484 : Int) * 1 * 716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH1)) = N3.frac (718208548272572290911416685230063236897066962787578255681558769157477438344916887155299041703358731638710940144847532484) (716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (718208548272572290911416685230063236897066962787578255681558769157477438344916887155299041703358731638710940144847532484 : Int) * 716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795 = (718208548272572290911416685230063236897066962787578255681558769157477438344916887155299041703358731638710940144847532484 : Int) * 716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P05LogY ^ 2) * q11EdgeS002G016082P05LogH1)) = q11EdgeS002G016082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P05LogY ^ 2) 0 5 q11EdgeS002G016082P05LogH1 q11EdgeS002G016082P05LogH0 q11EdgeS002G016082P05LogH1_exact hBridge32
theorem q11EdgeS002G016082P05LogP0_exact : (q11EdgeS002G016082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P05LogP0 := by
  have hBridge1 : q11EdgeS002G016082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082P05LogP1_exact : (q11EdgeS002G016082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P05LogP1 := by
  have hBridge1 : q11EdgeS002G016082P05LogP1 = N3.frac (2070581045844014073841) (354333814729847412688881) := rfl
  have hBridge2 : q11EdgeS002G016082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt4 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge8 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge10 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2070581045844014073841 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 1 * 354333814729847412688881 := rfl
  have hBridge15 : (q11EdgeS002G016082P05LogP0 * (q11EdgeS002G016082P05LogY ^ 2)) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2070581045844014073841 : Int) * 354333814729847412688881 = (2070581045844014073841 : Int) * 354333814729847412688881 := rfl
  have hBridge19 : (q11EdgeS002G016082P05LogP0 * (q11EdgeS002G016082P05LogY ^ 2)) = q11EdgeS002G016082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P05LogY ^ 2) 0 q11EdgeS002G016082P05LogP0 q11EdgeS002G016082P05LogP1 q11EdgeS002G016082P05LogP0_exact hBridge19
theorem q11EdgeS002G016082P05LogP2_exact : (q11EdgeS002G016082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P05LogP2 := by
  have hBridge1 : q11EdgeS002G016082P05LogP2 = N3.frac (4287305867408491111729169644531681000493281) (125552452261005831284843646052921774526501032161) := rfl
  have hBridge2 : q11EdgeS002G016082P05LogP1 = N3.frac (2070581045844014073841) (354333814729847412688881) := rfl
  have hBridge3 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt4 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge8 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge10 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge9.trans hBridge8
  have hInt11 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125552452261005831284843646052921774526501032161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2070581045844014073841 : Int) * (2070581045844014073841 : Int) * (125552452261005831284843646052921774526501032161 : Int) = (4287305867408491111729169644531681000493281 : Int) * 354333814729847412688881 * 354333814729847412688881 := rfl
  have hBridge15 : (q11EdgeS002G016082P05LogP1 * (q11EdgeS002G016082P05LogY ^ 2)) = N3.frac (4287305867408491111729169644531681000493281) (125552452261005831284843646052921774526501032161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125552452261005831284843646052921774526501032161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125552452261005831284843646052921774526501032161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4287305867408491111729169644531681000493281 : Int) * 125552452261005831284843646052921774526501032161 = (4287305867408491111729169644531681000493281 : Int) * 125552452261005831284843646052921774526501032161 := rfl
  have hBridge19 : (q11EdgeS002G016082P05LogP1 * (q11EdgeS002G016082P05LogY ^ 2)) = q11EdgeS002G016082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P05LogY ^ 2) 1 q11EdgeS002G016082P05LogP1 q11EdgeS002G016082P05LogP2 q11EdgeS002G016082P05LogP1_exact hBridge19
theorem q11EdgeS002G016082P05LogP3_exact : (q11EdgeS002G016082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P05LogP3 := by
  have hBridge1 : q11EdgeS002G016082P05LogP3 = N3.frac (8877214266791851458951258612042062151161401218272837827358362321) (44487479358329252114838522845763546169326502713740900749625174868101841) := rfl
  have hBridge2 : q11EdgeS002G016082P05LogP2 = N3.frac (4287305867408491111729169644531681000493281) (125552452261005831284843646052921774526501032161) := rfl
  have hBridge3 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt4 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge8 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge10 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge9.trans hBridge8
  have hInt11 : (125552452261005831284843646052921774526501032161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44487479358329252114838522845763546169326502713740900749625174868101841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4287305867408491111729169644531681000493281 : Int) * (2070581045844014073841 : Int) * (44487479358329252114838522845763546169326502713740900749625174868101841 : Int) = (8877214266791851458951258612042062151161401218272837827358362321 : Int) * 125552452261005831284843646052921774526501032161 * 354333814729847412688881 := rfl
  have hBridge15 : (q11EdgeS002G016082P05LogP2 * (q11EdgeS002G016082P05LogY ^ 2)) = N3.frac (8877214266791851458951258612042062151161401218272837827358362321) (44487479358329252114838522845763546169326502713740900749625174868101841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44487479358329252114838522845763546169326502713740900749625174868101841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44487479358329252114838522845763546169326502713740900749625174868101841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8877214266791851458951258612042062151161401218272837827358362321 : Int) * 44487479358329252114838522845763546169326502713740900749625174868101841 = (8877214266791851458951258612042062151161401218272837827358362321 : Int) * 44487479358329252114838522845763546169326502713740900749625174868101841 := rfl
  have hBridge19 : (q11EdgeS002G016082P05LogP2 * (q11EdgeS002G016082P05LogY ^ 2)) = q11EdgeS002G016082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P05LogY ^ 2) 2 q11EdgeS002G016082P05LogP2 q11EdgeS002G016082P05LogP3 q11EdgeS002G016082P05LogP2_exact hBridge19
theorem q11EdgeS002G016082P05LogP4_exact : (q11EdgeS002G016082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P05LogP4 := by
  have hBridge1 : q11EdgeS002G016082P05LogP4 = N3.frac (18380991600715274369034508052439693799510678314443895835435565748609464270965326144961) (15763418268752148276344904361821167279348025309979062807716731048038811558785684094598356329921) := rfl
  have hBridge2 : q11EdgeS002G016082P05LogP3 = N3.frac (8877214266791851458951258612042062151161401218272837827358362321) (44487479358329252114838522845763546169326502713740900749625174868101841) := rfl
  have hBridge3 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt4 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge8 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge10 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge9.trans hBridge8
  have hInt11 : (44487479358329252114838522845763546169326502713740900749625174868101841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15763418268752148276344904361821167279348025309979062807716731048038811558785684094598356329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8877214266791851458951258612042062151161401218272837827358362321 : Int) * (2070581045844014073841 : Int) * (15763418268752148276344904361821167279348025309979062807716731048038811558785684094598356329921 : Int) = (18380991600715274369034508052439693799510678314443895835435565748609464270965326144961 : Int) * 44487479358329252114838522845763546169326502713740900749625174868101841 * 354333814729847412688881 := rfl
  have hBridge15 : (q11EdgeS002G016082P05LogP3 * (q11EdgeS002G016082P05LogY ^ 2)) = N3.frac (18380991600715274369034508052439693799510678314443895835435565748609464270965326144961) (15763418268752148276344904361821167279348025309979062807716731048038811558785684094598356329921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15763418268752148276344904361821167279348025309979062807716731048038811558785684094598356329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15763418268752148276344904361821167279348025309979062807716731048038811558785684094598356329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18380991600715274369034508052439693799510678314443895835435565748609464270965326144961 : Int) * 15763418268752148276344904361821167279348025309979062807716731048038811558785684094598356329921 = (18380991600715274369034508052439693799510678314443895835435565748609464270965326144961 : Int) * 15763418268752148276344904361821167279348025309979062807716731048038811558785684094598356329921 := rfl
  have hBridge19 : (q11EdgeS002G016082P05LogP3 * (q11EdgeS002G016082P05LogY ^ 2)) = q11EdgeS002G016082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P05LogY ^ 2) 3 q11EdgeS002G016082P05LogP3 q11EdgeS002G016082P05LogP4 q11EdgeS002G016082P05LogP3_exact hBridge19
theorem q11EdgeS002G016082P05LogP5_exact : (q11EdgeS002G016082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P05LogP5 := by
  have hBridge1 : q11EdgeS002G016082P05LogP5 = N3.frac (38059332812259071152654089694004361950119785615679715929362369474423017801210026988265148877508761324065201) (5585512128349115758032211171316168112642833848780378441167081731825005870205700346677614341031964640311670321364308401) := rfl
  have hBridge2 : q11EdgeS002G016082P05LogP4 = N3.frac (18380991600715274369034508052439693799510678314443895835435565748609464270965326144961) (15763418268752148276344904361821167279348025309979062807716731048038811558785684094598356329921) := rfl
  have hBridge3 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt4 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge8 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge10 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge9.trans hBridge8
  have hInt11 : (15763418268752148276344904361821167279348025309979062807716731048038811558785684094598356329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5585512128349115758032211171316168112642833848780378441167081731825005870205700346677614341031964640311670321364308401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18380991600715274369034508052439693799510678314443895835435565748609464270965326144961 : Int) * (2070581045844014073841 : Int) * (5585512128349115758032211171316168112642833848780378441167081731825005870205700346677614341031964640311670321364308401 : Int) = (38059332812259071152654089694004361950119785615679715929362369474423017801210026988265148877508761324065201 : Int) * 15763418268752148276344904361821167279348025309979062807716731048038811558785684094598356329921 * 354333814729847412688881 := rfl
  have hBridge15 : (q11EdgeS002G016082P05LogP4 * (q11EdgeS002G016082P05LogY ^ 2)) = N3.frac (38059332812259071152654089694004361950119785615679715929362369474423017801210026988265148877508761324065201) (5585512128349115758032211171316168112642833848780378441167081731825005870205700346677614341031964640311670321364308401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5585512128349115758032211171316168112642833848780378441167081731825005870205700346677614341031964640311670321364308401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5585512128349115758032211171316168112642833848780378441167081731825005870205700346677614341031964640311670321364308401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38059332812259071152654089694004361950119785615679715929362369474423017801210026988265148877508761324065201 : Int) * 5585512128349115758032211171316168112642833848780378441167081731825005870205700346677614341031964640311670321364308401 = (38059332812259071152654089694004361950119785615679715929362369474423017801210026988265148877508761324065201 : Int) * 5585512128349115758032211171316168112642833848780378441167081731825005870205700346677614341031964640311670321364308401 := rfl
  have hBridge19 : (q11EdgeS002G016082P05LogP4 * (q11EdgeS002G016082P05LogY ^ 2)) = q11EdgeS002G016082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P05LogY ^ 2) 4 q11EdgeS002G016082P05LogP4 q11EdgeS002G016082P05LogP5 q11EdgeS002G016082P05LogP4_exact hBridge19
theorem q11EdgeS002G016082P05LogP6_exact : (q11EdgeS002G016082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P05LogP6 := by
  have hBridge1 : q11EdgeS002G016082P05LogP6 = N3.frac (78804933138532788892537081431993543843363298217234566089749670577837667820515453253180791877495892224227045479009056487112507041) (1979135819657771285489021668163359995749498532083400711905973267535344253056953770135181492422285412570658740551045370026063972291474347589281) := rfl
  have hBridge2 : q11EdgeS002G016082P05LogP5 = N3.frac (38059332812259071152654089694004361950119785615679715929362369474423017801210026988265148877508761324065201) (5585512128349115758032211171316168112642833848780378441167081731825005870205700346677614341031964640311670321364308401) := rfl
  have hBridge3 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hInt4 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge8 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge10 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge9.trans hBridge8
  have hInt11 : (5585512128349115758032211171316168112642833848780378441167081731825005870205700346677614341031964640311670321364308401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1979135819657771285489021668163359995749498532083400711905973267535344253056953770135181492422285412570658740551045370026063972291474347589281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38059332812259071152654089694004361950119785615679715929362369474423017801210026988265148877508761324065201 : Int) * (2070581045844014073841 : Int) * (1979135819657771285489021668163359995749498532083400711905973267535344253056953770135181492422285412570658740551045370026063972291474347589281 : Int) = (78804933138532788892537081431993543843363298217234566089749670577837667820515453253180791877495892224227045479009056487112507041 : Int) * 5585512128349115758032211171316168112642833848780378441167081731825005870205700346677614341031964640311670321364308401 * 354333814729847412688881 := rfl
  have hBridge15 : (q11EdgeS002G016082P05LogP5 * (q11EdgeS002G016082P05LogY ^ 2)) = N3.frac (78804933138532788892537081431993543843363298217234566089749670577837667820515453253180791877495892224227045479009056487112507041) (1979135819657771285489021668163359995749498532083400711905973267535344253056953770135181492422285412570658740551045370026063972291474347589281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1979135819657771285489021668163359995749498532083400711905973267535344253056953770135181492422285412570658740551045370026063972291474347589281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1979135819657771285489021668163359995749498532083400711905973267535344253056953770135181492422285412570658740551045370026063972291474347589281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78804933138532788892537081431993543843363298217234566089749670577837667820515453253180791877495892224227045479009056487112507041 : Int) * 1979135819657771285489021668163359995749498532083400711905973267535344253056953770135181492422285412570658740551045370026063972291474347589281 = (78804933138532788892537081431993543843363298217234566089749670577837667820515453253180791877495892224227045479009056487112507041 : Int) * 1979135819657771285489021668163359995749498532083400711905973267535344253056953770135181492422285412570658740551045370026063972291474347589281 := rfl
  have hBridge19 : (q11EdgeS002G016082P05LogP5 * (q11EdgeS002G016082P05LogY ^ 2)) = q11EdgeS002G016082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P05LogY ^ 2) 5 q11EdgeS002G016082P05LogP5 q11EdgeS002G016082P05LogP6 q11EdgeS002G016082P05LogP5_exact hBridge19
def q11EdgeS002G016082P05LogPositive : QI := ⟨((465276360155 : Rat) / 549755813888), ((116319090039 : Rat) / 137438953472)⟩
theorem q11EdgeS002G016082P05LogPositive_exact : logPos q11EdgeS002G016082P05LogArgument q11EdgeS002G016082P05LogK = q11EdgeS002G016082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082P05LogArgument q11EdgeS002G016082P05LogK q11EdgeS002G016082P05LogDown q11EdgeS002G016082P05LogUp q11EdgeS002G016082P05LogY q11EdgeS002G016082P05LogH0 q11EdgeS002G016082P05LogP6 q11EdgeS002G016082P05LogPositive
    q11EdgeS002G016082P05LogDown_exact q11EdgeS002G016082P05LogUp_exact q11EdgeS002G016082P05LogY_exact q11EdgeS002G016082P05LogH0_exact q11EdgeS002G016082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P05LogDown = N3.frac (320381544665) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G016082P05LogUp = N3.frac (1281526178661) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082P05LogY = N3.frac (45503637721) (595259451609) := rfl
  have hBridge7 : q11EdgeS002G016082P05LogH0 = N3.frac (718208548272572290911416685230063236897066962787578255681558769157477438344916887155299041703358731638710940144847532484) (716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795) := rfl
  have hBridge8 : q11EdgeS002G016082P05LogP6 = N3.frac (78804933138532788892537081431993543843363298217234566089749670577837667820515453253180791877495892224227045479009056487112507041) (1979135819657771285489021668163359995749498532083400711905973267535344253056953770135181492422285412570658740551045370026063972291474347589281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (320381544665 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320381544664 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (595259451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595259451608 rfl
  have hInt15 : (0 : Int) * 595259451609 ≤ (45503637721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45503637721 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G016082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45503637721 : Int) * (718208548272572290911416685230063236897066962787578255681558769157477438344916887155299041703358731638710940144847532484 : Int) * (426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155 : Int) = (32681101588720469886416125747583489069684735242163749225470760172312521752678211874969765859088106473389963279790457382932715228964 : Int) * 595259451609 * 716807389804803188947467100318908241122497010593481899949775488917542420009731544490293840432435462173331024575086244795 := rfl
  have hBridge21 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogH0) = N3.frac (32681101588720469886416125747583489069684735242163749225470760172312521752678211874969765859088106473389963279790457382932715228964) (426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (32681101588720469886416125747583489069684735242163749225470760172312521752678211874969765859088106473389963279790457382932715228964 : Int) * (426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155 : Int) = (65362203177440939772832251495166978139369470484327498450941520344625043505356423749939531718176212946779926559580914765865430457928 : Int) * 1 * 426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogH0)) = N3.frac (65362203177440939772832251495166978139369470484327498450941520344625043505356423749939531718176212946779926559580914765865430457928) (426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1979135819657771285489021668163359995749498532083400711905973267535344253056953770135181492422285412570658740551045370026063972291474347589281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1178099302669213657455342017580840045296695067144715600020949844404502863099712023054733176976975803737290636864297877433393326182975191252086459226603129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45503637721 : Int) * (78804933138532788892537081431993543843363298217234566089749670577837667820515453253180791877495892224227045479009056487112507041 : Int) * (1178099302669213657455342017580840045296695067144715600020949844404502863099712023054733176976975803737290636864297877433393326182975191252086459226603129 : Int) = (3585911128163423531245780154040110117859333492264726853826600581553017968052274836314849644509472492436888376727019016467592425761725693561 : Int) * 595259451609 * 1979135819657771285489021668163359995749498532083400711905973267535344253056953770135181492422285412570658740551045370026063972291474347589281 := rfl
  have hBridge31 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogP6) = N3.frac (3585911128163423531245780154040110117859333492264726853826600581553017968052274836314849644509472492436888376727019016467592425761725693561) (1178099302669213657455342017580840045296695067144715600020949844404502863099712023054733176976975803737290636864297877433393326182975191252086459226603129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (595259451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45503637721 : Int) * (45503637721 : Int) * (354333814729847412688881 : Int) = (2070581045844014073841 : Int) * 595259451609 * 595259451609 := rfl
  have hBridge36 : (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) = N3.frac (2070581045844014073841) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G016082P05LogY ^ 2) = (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogY) := pow_two q11EdgeS002G016082P05LogY
  have hBridge38 : (q11EdgeS002G016082P05LogY ^ 2) = N3.frac (2070581045844014073841) (354333814729847412688881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 354333814729847412688881 - (2070581045844014073841 : Int) * 1) * (354333814729847412688881 : Int) = (352263233684003398615040 : Int) * 1 * 354333814729847412688881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G016082P05LogY ^ 2)) = N3.frac (352263233684003398615040) (354333814729847412688881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1178099302669213657455342017580840045296695067144715600020949844404502863099712023054733176976975803737290636864297877433393326182975191252086459226603129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (354333814729847412688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1171214974996200730284450309373891301699667346033403896686701150190142639542911101756520308140798087001947579536369732364294371317544943741779743982223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (352263233684003398615040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3585911128163423531245780154040110117859333492264726853826600581553017968052274836314849644509472492436888376727019016467592425761725693561 : Int) * 354333814729847412688881 * (1171214974996200730284450309373891301699667346033403896686701150190142639542911101756520308140798087001947579536369732364294371317544943741779743982223360 : Int) = (3585911128163423531245780154040110117859333492264726853826600581553017968052274836314849644509472492436888376727019016467592425761725693561 : Int) * 1178099302669213657455342017580840045296695067144715600020949844404502863099712023054733176976975803737290636864297877433393326182975191252086459226603129 * (352263233684003398615040 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogP6) / ((1 : Rat) - (q11EdgeS002G016082P05LogY ^ 2))) = N3.frac (3585911128163423531245780154040110117859333492264726853826600581553017968052274836314849644509472492436888376727019016467592425761725693561) (1171214974996200730284450309373891301699667346033403896686701150190142639542911101756520308140798087001947579536369732364294371317544943741779743982223360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1171214974996200730284450309373891301699667346033403896686701150190142639542911101756520308140798087001947579536369732364294371317544943741779743982223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (585607487498100365142225154686945650849833673016701948343350575095071319771455550878260154070399043500973789768184866182147185658772471870889871991111680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3585911128163423531245780154040110117859333492264726853826600581553017968052274836314849644509472492436888376727019016467592425761725693561 : Int) * (585607487498100365142225154686945650849833673016701948343350575095071319771455550878260154070399043500973789768184866182147185658772471870889871991111680 : Int) = (3585911128163423531245780154040110117859333492264726853826600581553017968052274836314849644509472492436888376727019016467592425761725693561 : Int) * 1 * 1171214974996200730284450309373891301699667346033403896686701150190142639542911101756520308140798087001947579536369732364294371317544943741779743982223360 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogP6) / ((1 : Rat) - (q11EdgeS002G016082P05LogY ^ 2)))) = N3.frac (3585911128163423531245780154040110117859333492264726853826600581553017968052274836314849644509472492436888376727019016467592425761725693561) (585607487498100365142225154686945650849833673016701948343350575095071319771455550878260154070399043500973789768184866182147185658772471870889871991111680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G016082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G016082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G016082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G016082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1281526178661 : Int) * 274877906944 - (320381544665 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G016082P05LogUp - q11EdgeS002G016082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1281526178660 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (320381544665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1281526178660 : Int) = (1 : Int) * 1099511627776 * (320381544665 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G016082P05LogUp - q11EdgeS002G016082P05LogDown) / q11EdgeS002G016082P05LogDown) = N3.frac (1) (1281526178660) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (585607487498100365142225154686945650849833673016701948343350575095071319771455550878260154070399043500973789768184866182147185658772471870889871991111680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((65362203177440939772832251495166978139369470484327498450941520344625043505356423749939531718176212946779926559580914765865430457928 : Int) * 585607487498100365142225154686945650849833673016701948343350575095071319771455550878260154070399043500973789768184866182147185658772471870889871991111680 - (3585911128163423531245780154040110117859333492264726853826600581553017968052274836314849644509472492436888376727019016467592425761725693561 : Int) * 426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155) * (6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480 : Int) = (986772902228368578917842073892891466366112237586498435561999330683068458546713207393415487884161443336193459046727526924392392635877246030916151939715277 : Int) * 426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155 * 585607487498100365142225154686945650849833673016701948343350575095071319771455550878260154070399043500973789768184866182147185658772471870889871991111680 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogP6) / ((1 : Rat) - (q11EdgeS002G016082P05LogY ^ 2))))) = N3.frac (986772902228368578917842073892891466366112237586498435561999330683068458546713207393415487884161443336193459046727526924392392635877246030916151939715277) (6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G016082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (614326702354345704704711599498405662474457779234287398507772095303133441685296159711919946172179172373839539284709313202249435639047354753474101248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((986772902228368578917842073892891466366112237586498435561999330683068458546713207393415487884161443336193459046727526924392392635877246030916151939715277 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480) * (614326702354345704704711599498405662474457779234287398507772095303133441685296159711919946172179172373839539284709313202249435639047354753474101248000000000000000000000 : Int) = (519924818977688518576676925421193755535878597574830644926761648307866155559259711322628597045701550994191398005267084688533704865298103090832447393087074694330832180541 : Int) * 6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogP6) / ((1 : Rat) - (q11EdgeS002G016082P05LogY ^ 2))))) + ((q11EdgeS002G016082P05LogK : Rat) * L2.lo)) = N3.frac (519924818977688518576676925421193755535878597574830644926761648307866155559259711322628597045701550994191398005267084688533704865298103090832447393087074694330832180541) (614326702354345704704711599498405662474457779234287398507772095303133441685296159711919946172179172373839539284709313202249435639047354753474101248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (585607487498100365142225154686945650849833673016701948343350575095071319771455550878260154070399043500973789768184866182147185658772471870889871991111680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((65362203177440939772832251495166978139369470484327498450941520344625043505356423749939531718176212946779926559580914765865430457928 : Int) * 585607487498100365142225154686945650849833673016701948343350575095071319771455550878260154070399043500973789768184866182147185658772471870889871991111680 + (3585911128163423531245780154040110117859333492264726853826600581553017968052274836314849644509472492436888376727019016467592425761725693561 : Int) * 426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155) * (6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480 : Int) = (986772902228447468962661669210578873529501120009091340898829154673852643759507373788712637930560370028372667441561138468680387054239533064282909904973619 : Int) * 426686373764485843807043676045402708624168313118617899393970762175726157954987547616600896879082084629581488993391940320550830625155 * 585607487498100365142225154686945650849833673016701948343350575095071319771455550878260154070399043500973789768184866182147185658772471870889871991111680 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogP6) / ((1 : Rat) - (q11EdgeS002G016082P05LogY ^ 2))))) = N3.frac (986772902228447468962661669210578873529501120009091340898829154673852643759507373788712637930560370028372667441561138468680387054239533064282909904973619) (6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1281526178660 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((986772902228447468962661669210578873529501120009091340898829154673852643759507373788712637930560370028372667441561138468680387054239533064282909904973619 : Int) * 1281526178660 + (1 : Int) * 6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480) * (6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480 : Int) = (986772902233474039991600546756835925112747629480242755920663993476003014437792917066797397035750432470740464524944608464731410625768903325057335395069747 : Int) * 6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480 * 1281526178660 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogP6) / ((1 : Rat) - (q11EdgeS002G016082P05LogY ^ 2))))) + ((q11EdgeS002G016082P05LogUp - q11EdgeS002G016082P05LogDown) / q11EdgeS002G016082P05LogDown)) = N3.frac (986772902233474039991600546756835925112747629480242755920663993476003014437792917066797397035750432470740464524944608464731410625768903325057335395069747) (6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G016082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (614326702354345704704711599498405662474457779234287398507772095303133441685296159711919946172179172373839539284709313202249435639047354753474101248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((986772902233474039991600546756835925112747629480242755920663993476003014437792917066797397035750432470740464524944608464731410625768903325057335395069747 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480) * (614326702354345704704711599498405662474457779234287398507772095303133441685296159711919946172179172373839539284709313202249435639047354753474101248000000000000000000000 : Int) = (519924818978175413287236785195442218476399825277476969324612908797913446105949371013430951254559564165788675376958928772210017281121247128283695800222176698437333625539 : Int) * 6441682362479104016564476701556402159348170403183721431776856326045784517486011059660861694774389478510711687450033528003619042246497190579788591902228480 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogP6) / ((1 : Rat) - (q11EdgeS002G016082P05LogY ^ 2))))) + ((q11EdgeS002G016082P05LogUp - q11EdgeS002G016082P05LogDown) / q11EdgeS002G016082P05LogDown)) + ((q11EdgeS002G016082P05LogK : Rat) * L2.hi)) = N3.frac (519924818978175413287236785195442218476399825277476969324612908797913446105949371013430951254559564165788675376958928772210017281121247128283695800222176698437333625539) (614326702354345704704711599498405662474457779234287398507772095303133441685296159711919946172179172373839539284709313202249435639047354753474101248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (614326702354345704704711599498405662474457779234287398507772095303133441685296159711919946172179172373839539284709313202249435639047354753474101248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (930552720310 : Int) * 614326702354345704704711599498405662474457779234287398507772095303133441685296159711919946172179172373839539284709313202249435639047354753474101248000000000000000000000 ≤ (519924818977688518576676925421193755535878597574830644926761648307866155559259711322628597045701550994191398005267084688533704865298103090832447393087074694330832180541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392362223014716751463079834826115631114520865191218273511354456915784477955894797336396504310471580844928719578730254006108922131306676592291279989790929891318422306816 rfl
  have hInt114 : (519924818977688518576676925421193755535878597574830644926761648307866155559259711322628597045701550994191398005267084688533704865298103090832447393087074694330832180541 : Int) * 1099511627776 < ((930552720310 : Int)+1) * 614326702354345704704711599498405662474457779234287398507772095303133441685296159711919946172179172373839539284709313202249435639047354753474101248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221964479339628953241631764672290031359936914043069124996417638387348963729401362375523441861707591528910819705979059196140513507740678161182821258209070108681577693183 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogP6) / ((1 : Rat) - (q11EdgeS002G016082P05LogY ^ 2))))) + ((q11EdgeS002G016082P05LogK : Rat) * L2.lo))) = N3.frac (930552720310) 1099511627776 := root129_rdn_cert (930552720310 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (614326702354345704704711599498405662474457779234287398507772095303133441685296159711919946172179172373839539284709313202249435639047354753474101248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((930552720312 : Int)-1) * 614326702354345704704711599498405662474457779234287398507772095303133441685296159711919946172179172373839539284709313202249435639047354753474101248000000000000000000000 < (519924818978175413287236785195442218476399825277476969324612908797913446105949371013430951254559564165788675376958928772210017281121247128283695800222176698437333625539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313381916423566843428599610126216509858668127461713333148874237821815691212187969298875298502463261349759651800158355418683566044390164211260356024730170145565535371263 rfl
  have hInt118 : (519924818978175413287236785195442218476399825277476969324612908797913446105949371013430951254559564165788675376958928772210017281121247128283695800222176698437333625539 : Int) * 1099511627776 ≤ (930552720312 : Int) * 614326702354345704704711599498405662474457779234287398507772095303133441685296159711919946172179172373839539284709313202249435639047354753474101248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300944785930778861276111989372189152615789651772574065358897857481317750473108190413044647669715911024079887484550957783565869594657190542213745223269829854434464628736 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogP6) / ((1 : Rat) - (q11EdgeS002G016082P05LogY ^ 2))))) + ((q11EdgeS002G016082P05LogUp - q11EdgeS002G016082P05LogDown) / q11EdgeS002G016082P05LogDown)) + ((q11EdgeS002G016082P05LogK : Rat) * L2.hi))) = N3.frac (930552720312) 1099511627776 := root129_rup_cert (930552720312 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G016082P05LogPositive.lo = N3.frac (465276360155) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G016082P05LogPositive.hi = N3.frac (116319090039) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (930552720310 : Int) * 549755813888 = (465276360155 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogP6) / ((1 : Rat) - (q11EdgeS002G016082P05LogY ^ 2))))) + ((q11EdgeS002G016082P05LogK : Rat) * L2.lo))) = q11EdgeS002G016082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (930552720312 : Int) * 137438953472 = (116319090039 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P05LogY * q11EdgeS002G016082P05LogP6) / ((1 : Rat) - (q11EdgeS002G016082P05LogY ^ 2))))) + ((q11EdgeS002G016082P05LogUp - q11EdgeS002G016082P05LogDown) / q11EdgeS002G016082P05LogDown)) + ((q11EdgeS002G016082P05LogK : Rat) * L2.hi))) = q11EdgeS002G016082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G016082P05LogValue : QI := ⟨((465276360155 : Rat) / 549755813888), ((116319090039 : Rat) / 137438953472)⟩
theorem q11EdgeS002G016082P05LogValue_exact : logI q11EdgeS002G016082P05LogArgument = q11EdgeS002G016082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082P05LogArgument q11EdgeS002G016082P05LogK q11EdgeS002G016082P05LogPositive q11EdgeS002G016082P05LogValue q11EdgeS002G016082P05LogK_exact q11EdgeS002G016082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P05LogArgument = N3.frac (3596171030646180024607923372254053436489) (1542704288647764929650666900938006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1542704288647764929650666900938006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1542704288647764929650666900938006249999 rfl
  have hInt7 : (0 : Int) * 1542704288647764929650666900938006250000 < (3596171030646180024607923372254053436489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3596171030646180024607923372254053436488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P05LogPositive.lo = N3.frac (465276360155) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G016082P05LogPositive.hi = N3.frac (116319090039) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G016082P05LogValue.lo = N3.frac (465276360155) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G016082P05LogValue.hi = N3.frac (116319090039) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (465276360155 : Int) * 549755813888 = (465276360155 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G016082P05LogPositive.lo = q11EdgeS002G016082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116319090039 : Int) * 137438953472 = (116319090039 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G016082P05LogPositive.hi = q11EdgeS002G016082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082P05AtanMagnitude : Rat := ((4584625056021957841 : Rat) / 510227028125000000)
def q11EdgeS002G016082P05AtanReduced : Rat := ((510227028125000000 : Rat) / 4584625056021957841)
def q11EdgeS002G016082P05AtanRatio : Rat := ((510227028125000000 : Rat) / 4584625056021957841)
def q11EdgeS002G016082P05AtanDown : Rat := ((122365633693 : Rat) / 1099511627776)
def q11EdgeS002G016082P05AtanUp : Rat := ((61182816847 : Rat) / 549755813888)
def q11EdgeS002G016082P05AtanIndex : Nat := 0
theorem q11EdgeS002G016082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082P05AtanArgument = q11EdgeS002G016082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082P05AtanArgument = N3.frac (4584625056021957841) (510227028125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (510227028125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510227028124999999 rfl
  have hInt5 : (0 : Int) * 510227028125000000 ≤ (4584625056021957841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4584625056021957841 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082P05AtanMagnitude = N3.frac (4584625056021957841) (510227028125000000) := rfl
  have hInt8 : (510227028125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (510227028125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4584625056021957841 : Int) * 510227028125000000 = (4584625056021957841 : Int) * 510227028125000000 := rfl
  have hBridge11 : q11EdgeS002G016082P05AtanArgument = q11EdgeS002G016082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082P05AtanMagnitude = q11EdgeS002G016082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G016082P05AtanMagnitude = N3.frac (4584625056021957841) (510227028125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (510227028125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510227028124999999 rfl
  have hInt5 : (1 : Int) * 510227028125000000 < (4584625056021957841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4074398027896957840 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (510227028125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4584625056021957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4584625056021957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 510227028125000000 * (4584625056021957841 : Int) = (510227028125000000 : Int) * 1 * (4584625056021957841 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082P05AtanMagnitude) = N3.frac (510227028125000000) (4584625056021957841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082P05AtanReduced = N3.frac (510227028125000000) (4584625056021957841) := rfl
  have hInt14 : (4584625056021957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4584625056021957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (510227028125000000 : Int) * 4584625056021957841 = (510227028125000000 : Int) * 4584625056021957841 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082P05AtanMagnitude) = q11EdgeS002G016082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082P05AtanIndex_exact : atIdx q11EdgeS002G016082P05AtanReduced = q11EdgeS002G016082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G016082P05AtanReduced = N3.frac (510227028125000000) (4584625056021957841) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4584625056021957841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4584625056021957840 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (510227028125000000 : Int) * 8 < (1 : Int) * 4584625056021957841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502808831021957840 rfl
  have hBridge13 : q11EdgeS002G016082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G016082P05AtanIndex]
theorem q11EdgeS002G016082P05AtanRatio_exact : (q11EdgeS002G016082P05AtanReduced - (q11EdgeS002G016082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082P05AtanReduced * ((q11EdgeS002G016082P05AtanIndex : Rat) / 4)) = q11EdgeS002G016082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G016082P05AtanReduced = N3.frac (510227028125000000) (4584625056021957841) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G016082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G016082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G016082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4584625056021957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4584625056021957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((510227028125000000 : Int) * 1 - (0 : Int) * 4584625056021957841) * (4584625056021957841 : Int) = (510227028125000000 : Int) * 4584625056021957841 * 1 := rfl
  have hBridge16 : (q11EdgeS002G016082P05AtanReduced - ((q11EdgeS002G016082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (510227028125000000) (4584625056021957841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4584625056021957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (510227028125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4584625056021957841 * 1 := rfl
  have hBridge22 : (q11EdgeS002G016082P05AtanReduced * ((q11EdgeS002G016082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082P05AtanReduced * ((q11EdgeS002G016082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4584625056021957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4584625056021957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (510227028125000000 : Int) * 1 * (4584625056021957841 : Int) = (510227028125000000 : Int) * 4584625056021957841 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P05AtanReduced - ((q11EdgeS002G016082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P05AtanReduced * ((q11EdgeS002G016082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (510227028125000000) (4584625056021957841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082P05AtanRatio = N3.frac (510227028125000000) (4584625056021957841) := rfl
  have hInt35 : (4584625056021957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4584625056021957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (510227028125000000 : Int) * 4584625056021957841 = (510227028125000000 : Int) * 4584625056021957841 := rfl
  have hBridge38 : ((q11EdgeS002G016082P05AtanReduced - ((q11EdgeS002G016082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P05AtanReduced * ((q11EdgeS002G016082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082P05AtanDown_exact : rdn q11EdgeS002G016082P05AtanRatio = q11EdgeS002G016082P05AtanDown := by
  have hBridge1 : q11EdgeS002G016082P05AtanRatio = N3.frac (510227028125000000) (4584625056021957841) := rfl
  have hInt2 : 0 < (4584625056021957841 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (122365633693 : Int) * 4584625056021957841 ≤ (510227028125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4097186263504863187 rfl
  have hInt4 : (510227028125000000 : Int) * 1099511627776 < ((122365633693 : Int)+1) * 4584625056021957841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487438792517094653 rfl
  have hBridge5 : (rdn q11EdgeS002G016082P05AtanRatio) = N3.frac (122365633693) 1099511627776 := root129_rdn_cert (122365633693 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122365633693 : Int) * 1099511627776 = (122365633693 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082P05AtanRatio) = q11EdgeS002G016082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082P05AtanUp_exact : rup q11EdgeS002G016082P05AtanRatio = q11EdgeS002G016082P05AtanUp := by
  have hBridge1 : q11EdgeS002G016082P05AtanRatio = N3.frac (510227028125000000) (4584625056021957841) := rfl
  have hInt2 : 0 < (4584625056021957841 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((122365633694 : Int)-1) * 4584625056021957841 < (510227028125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4097186263504863186 rfl
  have hInt4 : (510227028125000000 : Int) * 1099511627776 ≤ (122365633694 : Int) * 4584625056021957841 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487438792517094654 rfl
  have hBridge5 : (rup q11EdgeS002G016082P05AtanRatio) = N3.frac (122365633694) 1099511627776 := root129_rup_cert (122365633694 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P05AtanUp = N3.frac (61182816847) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122365633694 : Int) * 549755813888 = (61182816847 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082P05AtanRatio) = q11EdgeS002G016082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082P05AtanH0 : Rat := ((8910827715665738969871953964685038297173509670884040170514060529678982089320100701432567201761320492331105630121682501088333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G016082P05AtanH1 : Rat := ((2448891934420586195495885588897999738594577201350014814563943593737582694470689824213724243599625243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G016082P05AtanH2 : Rat := ((1213695941143178565001355128875568783333776934416729928843909156605700417213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G016082P05AtanH3 : Rat := ((143308958380788783969153048056164294621128790544239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G016082P05AtanH4 : Rat := ((13163423880979115810403695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G016082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P05AtanP1 : Rat := ((14973348309089456818249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G016082P05AtanP2 : Rat := ((224201159585312095677522371504213234619426001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G016082P05AtanP3 : Rat := ((3357042053772628331434514119025246440266486430691072695456161892249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G016082P05AtanP4 : Rat := ((50266159959398581797829061225759463977663729930208972357660749678521072759483038714852001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G016082P05AtanP5 : Rat := ((752652721232480914155085033927019691183540681847168731152213454889344121130863866240172321444129054990390966249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G016082P05AtanP6 : Rat := ((11269731350797946409526725964915280735671920476413461023511970663152328081642000056727306746390662765860006443813715754050188286278001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G016082P05AtanH6_exact : hsum (-q11EdgeS002G016082P05AtanDown ^ 2) 6 0 = q11EdgeS002G016082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122365633693 : Int) * (122365633693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05AtanDown ^ 2) = (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) := pow_two q11EdgeS002G016082P05AtanDown
  have hBridge8 : (q11EdgeS002G016082P05AtanDown ^ 2) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P05AtanDown ^ 2)) = N3.frac (-14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082P05AtanH5_exact : hsum (-q11EdgeS002G016082P05AtanDown ^ 2) 5 1 = q11EdgeS002G016082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122365633693 : Int) * (122365633693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05AtanDown ^ 2) = (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) := pow_two q11EdgeS002G016082P05AtanDown
  have hBridge8 : (q11EdgeS002G016082P05AtanDown ^ 2) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P05AtanDown ^ 2)) = N3.frac (-14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14973348309089456818249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH6)) = q11EdgeS002G016082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P05AtanDown ^ 2) 5 0 q11EdgeS002G016082P05AtanH6 q11EdgeS002G016082P05AtanH5 q11EdgeS002G016082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_824fe8fafefecaef : q11EdgeS002G016082P05AtanH4 = N3.frac (13163423880979115810403695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanH4_exact : hsum (-q11EdgeS002G016082P05AtanDown ^ 2) 4 2 = q11EdgeS002G016082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122365633693 : Int) * (122365633693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05AtanDown ^ 2) = (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) := pow_two q11EdgeS002G016082P05AtanDown
  have hBridge8 : (q11EdgeS002G016082P05AtanDown ^ 2) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P05AtanDown ^ 2)) = N3.frac (-14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P05AtanH4 = N3.frac (13163423880979115810403695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_824fe8fafefecaef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14973348309089456818249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14973348309089456818249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH5) = N3.frac (-14973348309089456818249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14973348309089456818249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13163423880979115810403695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH5)) = N3.frac (13163423880979115810403695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13163423880979115810403695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13163423880979115810403695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH5)) = q11EdgeS002G016082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P05AtanDown ^ 2) 4 1 q11EdgeS002G016082P05AtanH5 q11EdgeS002G016082P05AtanH4 q11EdgeS002G016082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2f0d06d7bfa05721 : q11EdgeS002G016082P05AtanH3 = N3.frac (143308958380788783969153048056164294621128790544239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanH3_exact : hsum (-q11EdgeS002G016082P05AtanDown ^ 2) 3 3 = q11EdgeS002G016082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122365633693 : Int) * (122365633693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05AtanDown ^ 2) = (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) := pow_two q11EdgeS002G016082P05AtanDown
  have hBridge8 : (q11EdgeS002G016082P05AtanDown ^ 2) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P05AtanDown ^ 2)) = N3.frac (-14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P05AtanH3 = N3.frac (143308958380788783969153048056164294621128790544239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f0d06d7bfa05721
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P05AtanH4 = N3.frac (13163423880979115810403695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_824fe8fafefecaef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14973348309089456818249 : Int) * (13163423880979115810403695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-197100530710086419001678626106817760686933030055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH4) = N3.frac (-197100530710086419001678626106817760686933030055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-197100530710086419001678626106817760686933030055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143308958380788783969153048056164294621128790544239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH4)) = N3.frac (143308958380788783969153048056164294621128790544239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143308958380788783969153048056164294621128790544239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143308958380788783969153048056164294621128790544239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH4)) = q11EdgeS002G016082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P05AtanDown ^ 2) 3 2 q11EdgeS002G016082P05AtanH4 q11EdgeS002G016082P05AtanH3 q11EdgeS002G016082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e33c67b5ff55e98a : q11EdgeS002G016082P05AtanH2 = N3.frac (1213695941143178565001355128875568783333776934416729928843909156605700417213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanH2_exact : hsum (-q11EdgeS002G016082P05AtanDown ^ 2) 2 4 = q11EdgeS002G016082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122365633693 : Int) * (122365633693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05AtanDown ^ 2) = (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) := pow_two q11EdgeS002G016082P05AtanDown
  have hBridge8 : (q11EdgeS002G016082P05AtanDown ^ 2) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P05AtanDown ^ 2)) = N3.frac (-14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P05AtanH2 = N3.frac (1213695941143178565001355128875568783333776934416729928843909156605700417213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e33c67b5ff55e98a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P05AtanH3 = N3.frac (143308958380788783969153048056164294621128790544239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f0d06d7bfa05721
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14973348309089456818249 : Int) * (143308958380788783969153048056164294621128790544239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2145814949648355079974007827854749626933881223614801826872788178017017511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH3) = N3.frac (-2145814949648355079974007827854749626933881223614801826872788178017017511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2145814949648355079974007827854749626933881223614801826872788178017017511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213695941143178565001355128875568783333776934416729928843909156605700417213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH3)) = N3.frac (1213695941143178565001355128875568783333776934416729928843909156605700417213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213695941143178565001355128875568783333776934416729928843909156605700417213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213695941143178565001355128875568783333776934416729928843909156605700417213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH3)) = q11EdgeS002G016082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P05AtanDown ^ 2) 2 3 q11EdgeS002G016082P05AtanH3 q11EdgeS002G016082P05AtanH2 q11EdgeS002G016082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e13e1e073572f3f4 : q11EdgeS002G016082P05AtanH1 = N3.frac (2448891934420586195495885588897999738594577201350014814563943593737582694470689824213724243599625243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanH1_exact : hsum (-q11EdgeS002G016082P05AtanDown ^ 2) 1 5 = q11EdgeS002G016082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122365633693 : Int) * (122365633693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05AtanDown ^ 2) = (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) := pow_two q11EdgeS002G016082P05AtanDown
  have hBridge8 : (q11EdgeS002G016082P05AtanDown ^ 2) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P05AtanDown ^ 2)) = N3.frac (-14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P05AtanH1 = N3.frac (2448891934420586195495885588897999738594577201350014814563943593737582694470689824213724243599625243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e13e1e073572f3f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P05AtanH2 = N3.frac (1213695941143178565001355128875568783333776934416729928843909156605700417213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e33c67b5ff55e98a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14973348309089456818249 : Int) * (1213695941143178565001355128875568783333776934416729928843909156605700417213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18173092068064949670364481727832953771546521971919134724889463297081088805950011062796966812120037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH2) = N3.frac (-18173092068064949670364481727832953771546521971919134724889463297081088805950011062796966812120037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18173092068064949670364481727832953771546521971919134724889463297081088805950011062796966812120037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448891934420586195495885588897999738594577201350014814563943593737582694470689824213724243599625243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH2)) = N3.frac (2448891934420586195495885588897999738594577201350014814563943593737582694470689824213724243599625243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448891934420586195495885588897999738594577201350014814563943593737582694470689824213724243599625243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448891934420586195495885588897999738594577201350014814563943593737582694470689824213724243599625243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH2)) = q11EdgeS002G016082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P05AtanDown ^ 2) 1 4 q11EdgeS002G016082P05AtanH2 q11EdgeS002G016082P05AtanH1 q11EdgeS002G016082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_371710639f405968 : q11EdgeS002G016082P05AtanH0 = N3.frac (8910827715665738969871953964685038297173509670884040170514060529678982089320100701432567201761320492331105630121682501088333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanH0_exact : hsum (-q11EdgeS002G016082P05AtanDown ^ 2) 0 6 = q11EdgeS002G016082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122365633693 : Int) * (122365633693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P05AtanDown ^ 2) = (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) := pow_two q11EdgeS002G016082P05AtanDown
  have hBridge8 : (q11EdgeS002G016082P05AtanDown ^ 2) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P05AtanDown ^ 2)) = N3.frac (-14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P05AtanH0 = N3.frac (8910827715665738969871953964685038297173509670884040170514060529678982089320100701432567201761320492331105630121682501088333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_371710639f405968
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P05AtanH1 = N3.frac (2448891934420586195495885588897999738594577201350014814563943593737582694470689824213724243599625243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e13e1e073572f3f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14973348309089456818249 : Int) * (2448891934420586195495885588897999738594577201350014814563943593737582694470689824213724243599625243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-36668111905399293285805966305397847378920901269219301444174140734361920968254037959153947354357093594298860763887563459507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH1) = N3.frac (-36668111905399293285805966305397847378920901269219301444174140734361920968254037959153947354357093594298860763887563459507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-36668111905399293285805966305397847378920901269219301444174140734361920968254037959153947354357093594298860763887563459507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8910827715665738969871953964685038297173509670884040170514060529678982089320100701432567201761320492331105630121682501088333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH1)) = N3.frac (8910827715665738969871953964685038297173509670884040170514060529678982089320100701432567201761320492331105630121682501088333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8910827715665738969871953964685038297173509670884040170514060529678982089320100701432567201761320492331105630121682501088333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8910827715665738969871953964685038297173509670884040170514060529678982089320100701432567201761320492331105630121682501088333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P05AtanDown ^ 2)) * q11EdgeS002G016082P05AtanH1)) = q11EdgeS002G016082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P05AtanDown ^ 2) 0 5 q11EdgeS002G016082P05AtanH1 q11EdgeS002G016082P05AtanH0 q11EdgeS002G016082P05AtanH1_exact hBridge33
theorem q11EdgeS002G016082P05AtanP0_exact : (q11EdgeS002G016082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G016082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8655be0a01c5e83f : q11EdgeS002G016082P05AtanP1 = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanP1_exact : (q11EdgeS002G016082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G016082P05AtanP1 = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8655be0a01c5e83f
  have hBridge2 : q11EdgeS002G016082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122365633693 : Int) * (122365633693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P05AtanDown ^ 2) = (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) := pow_two q11EdgeS002G016082P05AtanDown
  have hBridge10 : (q11EdgeS002G016082P05AtanDown ^ 2) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14973348309089456818249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P05AtanP0 * (q11EdgeS002G016082P05AtanDown ^ 2)) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14973348309089456818249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14973348309089456818249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P05AtanP0 * (q11EdgeS002G016082P05AtanDown ^ 2)) = q11EdgeS002G016082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P05AtanDown ^ 2) 0 q11EdgeS002G016082P05AtanP0 q11EdgeS002G016082P05AtanP1 q11EdgeS002G016082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a97d2dafeeac83ad : q11EdgeS002G016082P05AtanP2 = N3.frac (224201159585312095677522371504213234619426001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanP2_exact : (q11EdgeS002G016082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G016082P05AtanP2 = N3.frac (224201159585312095677522371504213234619426001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a97d2dafeeac83ad
  have hBridge2 : q11EdgeS002G016082P05AtanP1 = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8655be0a01c5e83f
  have hBridge3 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122365633693 : Int) * (122365633693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P05AtanDown ^ 2) = (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) := pow_two q11EdgeS002G016082P05AtanDown
  have hBridge10 : (q11EdgeS002G016082P05AtanDown ^ 2) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14973348309089456818249 : Int) * (14973348309089456818249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (224201159585312095677522371504213234619426001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P05AtanP1 * (q11EdgeS002G016082P05AtanDown ^ 2)) = N3.frac (224201159585312095677522371504213234619426001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (224201159585312095677522371504213234619426001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (224201159585312095677522371504213234619426001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P05AtanP1 * (q11EdgeS002G016082P05AtanDown ^ 2)) = q11EdgeS002G016082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P05AtanDown ^ 2) 1 q11EdgeS002G016082P05AtanP1 q11EdgeS002G016082P05AtanP2 q11EdgeS002G016082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eebcf5ae7c7ebde9 : q11EdgeS002G016082P05AtanP3 = N3.frac (3357042053772628331434514119025246440266486430691072695456161892249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanP3_exact : (q11EdgeS002G016082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G016082P05AtanP3 = N3.frac (3357042053772628331434514119025246440266486430691072695456161892249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eebcf5ae7c7ebde9
  have hBridge2 : q11EdgeS002G016082P05AtanP2 = N3.frac (224201159585312095677522371504213234619426001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a97d2dafeeac83ad
  have hBridge3 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122365633693 : Int) * (122365633693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P05AtanDown ^ 2) = (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) := pow_two q11EdgeS002G016082P05AtanDown
  have hBridge10 : (q11EdgeS002G016082P05AtanDown ^ 2) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (224201159585312095677522371504213234619426001 : Int) * (14973348309089456818249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3357042053772628331434514119025246440266486430691072695456161892249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P05AtanP2 * (q11EdgeS002G016082P05AtanDown ^ 2)) = N3.frac (3357042053772628331434514119025246440266486430691072695456161892249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3357042053772628331434514119025246440266486430691072695456161892249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3357042053772628331434514119025246440266486430691072695456161892249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P05AtanP2 * (q11EdgeS002G016082P05AtanDown ^ 2)) = q11EdgeS002G016082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P05AtanDown ^ 2) 2 q11EdgeS002G016082P05AtanP2 q11EdgeS002G016082P05AtanP3 q11EdgeS002G016082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_54c5ea943d3c06ed : q11EdgeS002G016082P05AtanP4 = N3.frac (50266159959398581797829061225759463977663729930208972357660749678521072759483038714852001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanP4_exact : (q11EdgeS002G016082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G016082P05AtanP4 = N3.frac (50266159959398581797829061225759463977663729930208972357660749678521072759483038714852001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54c5ea943d3c06ed
  have hBridge2 : q11EdgeS002G016082P05AtanP3 = N3.frac (3357042053772628331434514119025246440266486430691072695456161892249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eebcf5ae7c7ebde9
  have hBridge3 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122365633693 : Int) * (122365633693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P05AtanDown ^ 2) = (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) := pow_two q11EdgeS002G016082P05AtanDown
  have hBridge10 : (q11EdgeS002G016082P05AtanDown ^ 2) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3357042053772628331434514119025246440266486430691072695456161892249 : Int) * (14973348309089456818249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (50266159959398581797829061225759463977663729930208972357660749678521072759483038714852001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P05AtanP3 * (q11EdgeS002G016082P05AtanDown ^ 2)) = N3.frac (50266159959398581797829061225759463977663729930208972357660749678521072759483038714852001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50266159959398581797829061225759463977663729930208972357660749678521072759483038714852001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (50266159959398581797829061225759463977663729930208972357660749678521072759483038714852001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P05AtanP3 * (q11EdgeS002G016082P05AtanDown ^ 2)) = q11EdgeS002G016082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P05AtanDown ^ 2) 3 q11EdgeS002G016082P05AtanP3 q11EdgeS002G016082P05AtanP4 q11EdgeS002G016082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_22dd5f3b85b4dccf : q11EdgeS002G016082P05AtanP5 = N3.frac (752652721232480914155085033927019691183540681847168731152213454889344121130863866240172321444129054990390966249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanP5_exact : (q11EdgeS002G016082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G016082P05AtanP5 = N3.frac (752652721232480914155085033927019691183540681847168731152213454889344121130863866240172321444129054990390966249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_22dd5f3b85b4dccf
  have hBridge2 : q11EdgeS002G016082P05AtanP4 = N3.frac (50266159959398581797829061225759463977663729930208972357660749678521072759483038714852001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54c5ea943d3c06ed
  have hBridge3 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122365633693 : Int) * (122365633693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P05AtanDown ^ 2) = (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) := pow_two q11EdgeS002G016082P05AtanDown
  have hBridge10 : (q11EdgeS002G016082P05AtanDown ^ 2) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50266159959398581797829061225759463977663729930208972357660749678521072759483038714852001 : Int) * (14973348309089456818249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (752652721232480914155085033927019691183540681847168731152213454889344121130863866240172321444129054990390966249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P05AtanP4 * (q11EdgeS002G016082P05AtanDown ^ 2)) = N3.frac (752652721232480914155085033927019691183540681847168731152213454889344121130863866240172321444129054990390966249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (752652721232480914155085033927019691183540681847168731152213454889344121130863866240172321444129054990390966249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (752652721232480914155085033927019691183540681847168731152213454889344121130863866240172321444129054990390966249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P05AtanP4 * (q11EdgeS002G016082P05AtanDown ^ 2)) = q11EdgeS002G016082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P05AtanDown ^ 2) 4 q11EdgeS002G016082P05AtanP4 q11EdgeS002G016082P05AtanP5 q11EdgeS002G016082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3909d412e8770349 : q11EdgeS002G016082P05AtanP6 = N3.frac (11269731350797946409526725964915280735671920476413461023511970663152328081642000056727306746390662765860006443813715754050188286278001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanP6_exact : (q11EdgeS002G016082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G016082P05AtanP6 = N3.frac (11269731350797946409526725964915280735671920476413461023511970663152328081642000056727306746390662765860006443813715754050188286278001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3909d412e8770349
  have hBridge2 : q11EdgeS002G016082P05AtanP5 = N3.frac (752652721232480914155085033927019691183540681847168731152213454889344121130863866240172321444129054990390966249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_22dd5f3b85b4dccf
  have hBridge3 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122365633693 : Int) * (122365633693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14973348309089456818249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P05AtanDown ^ 2) = (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanDown) := pow_two q11EdgeS002G016082P05AtanDown
  have hBridge10 : (q11EdgeS002G016082P05AtanDown ^ 2) = N3.frac (14973348309089456818249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (752652721232480914155085033927019691183540681847168731152213454889344121130863866240172321444129054990390966249 : Int) * (14973348309089456818249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11269731350797946409526725964915280735671920476413461023511970663152328081642000056727306746390662765860006443813715754050188286278001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P05AtanP5 * (q11EdgeS002G016082P05AtanDown ^ 2)) = N3.frac (11269731350797946409526725964915280735671920476413461023511970663152328081642000056727306746390662765860006443813715754050188286278001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11269731350797946409526725964915280735671920476413461023511970663152328081642000056727306746390662765860006443813715754050188286278001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11269731350797946409526725964915280735671920476413461023511970663152328081642000056727306746390662765860006443813715754050188286278001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P05AtanP5 * (q11EdgeS002G016082P05AtanDown ^ 2)) = q11EdgeS002G016082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P05AtanDown ^ 2) 5 q11EdgeS002G016082P05AtanP5 q11EdgeS002G016082P05AtanP6 q11EdgeS002G016082P05AtanP5_exact hBridge19
def q11EdgeS002G016082P05AtanSeries : QI := ⟨((17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227 : Rat) / (45045 * 2 ^ 520)), ((17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G016082P05AtanShifted : QI := ⟨((17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227 : Rat) / (45045 * 2 ^ 520)), ((17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G016082P05AtanPositive : QI := ⟨((4305423008370976374215538982062729005920032040917772425209443600762958956666708746079388699114740228417333507467772282988387410063556733894873045832532089965102223051653811807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4305423008373840750798691703382837868638896543584247642288343926024279057038896439800446743078566255446896293678400214644707548618686197844716361101547227165300463193730937249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G016082P05AtanValue : QI := ⟨((802622332137 : Rat) / 549755813888), ((401311166069 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_4504c7f854d5562b : q11EdgeS002G016082P05AtanSeries.lo = N3.frac (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70b1f42c58242bbb : q11EdgeS002G016082P05AtanSeries.hi = N3.frac (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanSeries_exact : atser q11EdgeS002G016082P05AtanRatio = q11EdgeS002G016082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082P05AtanRatio q11EdgeS002G016082P05AtanDown q11EdgeS002G016082P05AtanUp q11EdgeS002G016082P05AtanH0 q11EdgeS002G016082P05AtanP6 q11EdgeS002G016082P05AtanSeries
    q11EdgeS002G016082P05AtanDown_exact q11EdgeS002G016082P05AtanUp_exact q11EdgeS002G016082P05AtanH0_exact q11EdgeS002G016082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P05AtanDown = N3.frac (122365633693) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082P05AtanUp = N3.frac (61182816847) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G016082P05AtanH0 = N3.frac (8910827715665738969871953964685038297173509670884040170514060529678982089320100701432567201761320492331105630121682501088333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_371710639f405968
  have hBridge7 : q11EdgeS002G016082P05AtanP6 = N3.frac (11269731350797946409526725964915280735671920476413461023511970663152328081642000056727306746390662765860006443813715754050188286278001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3909d412e8770349
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (122365633693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122365633693 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G016082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (122365633693 : Int) * (8910827715665738969871953964685038297173509670884040170514060529678982089320100701432567201761320492331105630121682501088333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1090379080156585772417506681956808454389610161650589446985020790280727877222851249853369878551331767780562487205159747945023029714003769 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanH0) = N3.frac (1090379080156585772417506681956808454389610161650589446985020790280727877222851249853369878551331767780562487205159747945023029714003769) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (122365633693 : Int) * (11269731350797946409526725964915280735671920476413461023511970663152328081642000056727306746390662765860006443813715754050188286278001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1379027818290259593604791914916415212279489779242635618017398662567860070698362376905378837719287489882719774622328727889328620976373288730287693 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanP6) = N3.frac (1379027818290259593604791914916415212279489779242635618017398662567860070698362376905378837719287489882719774622328727889328620976373288730287693) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1379027818290259593604791914916415212279489779242635618017398662567860070698362376905378837719287489882719774622328727889328620976373288730287693 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1379027818290259593604791914916415212279489779242635618017398662567860070698362376905378837719287489882719774622328727889328620976373288730287693 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanP6) / (13 : Rat)) = N3.frac (1379027818290259593604791914916415212279489779242635618017398662567860070698362376905378837719287489882719774622328727889328620976373288730287693) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1090379080156585772417506681956808454389610161650589446985020790280727877222851249853369878551331767780562487205159747945023029714003769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1379027818290259593604791914916415212279489779242635618017398662567860070698362376905378837719287489882719774622328727889328620976373288730287693 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanH0) - ((q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanP6) / (13 : Rat))) = N3.frac (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1090379080156585772417506681956808454389610161650589446985020790280727877222851249853369878551331767780562487205159747945023029714003769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1379027818290259593604791914916415212279489779242635618017398662567860070698362376905378837719287489882719774622328727889328620976373288730287693 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17136436501201074996512721466492889970936160379902685693480172128559188778129912824435025331648359118665746402808014188789075492230511672643998961906201157361717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanH0) + ((q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanP6) / (13 : Rat))) = N3.frac (17136436501201074996512721466492889970936160379902685693480172128559188778129912824435025331648359118665746402808014188789075492230511672643998961906201157361717) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61182816847 : Int) * 1099511627776 - (122365633693 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G016082P05AtanUp - q11EdgeS002G016082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17136436501201074996512721466492889970936160379902685693480172128559188778129912824435025331648359118665746402808014188789075492230511672643998961906201157361717 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanH0) + ((q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P05AtanUp - q11EdgeS002G016082P05AtanDown)) = N3.frac (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G016082P05AtanSeries.lo = N3.frac (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4504c7f854d5562b
  have hBridge52 : q11EdgeS002G016082P05AtanSeries.hi = N3.frac (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70b1f42c58242bbb
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanH0) - ((q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanP6) / (13 : Rat))) = q11EdgeS002G016082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanH0) + ((q11EdgeS002G016082P05AtanDown * q11EdgeS002G016082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P05AtanUp - q11EdgeS002G016082P05AtanDown)) = q11EdgeS002G016082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fb156e8f446757fb : q11EdgeS002G016082P05AtanShifted.lo = N3.frac (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79f4957e053a802a : q11EdgeS002G016082P05AtanShifted.hi = N3.frac (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanShifted_exact : atanS q11EdgeS002G016082P05AtanReduced = q11EdgeS002G016082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082P05AtanReduced q11EdgeS002G016082P05AtanRatio q11EdgeS002G016082P05AtanIndex q11EdgeS002G016082P05AtanSeries q11EdgeS002G016082P05AtanShifted
    q11EdgeS002G016082P05AtanIndex_exact q11EdgeS002G016082P05AtanRatio_exact q11EdgeS002G016082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P05AtanSeries.lo = N3.frac (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4504c7f854d5562b
  have hBridge5 : q11EdgeS002G016082P05AtanSeries.hi = N3.frac (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70b1f42c58242bbb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G016082P05AtanSeries.lo) = N3.frac (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G016082P05AtanSeries.hi) = N3.frac (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G016082P05AtanShifted.lo = N3.frac (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb156e8f446757fb
  have hBridge17 : q11EdgeS002G016082P05AtanShifted.hi = N3.frac (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79f4957e053a802a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G016082P05AtanSeries.lo) = q11EdgeS002G016082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G016082P05AtanSeries.hi) = q11EdgeS002G016082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G016082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ee5dbe7fec933511 : q11EdgeS002G016082P05AtanPositive.lo = N3.frac (4305423008370976374215538982062729005920032040917772425209443600762958956666708746079388699114740228417333507467772282988387410063556733894873045832532089965102223051653811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81a130ef1e8d9c66 : q11EdgeS002G016082P05AtanPositive.hi = N3.frac (4305423008373840750798691703382837868638896543584247642288343926024279057038896439800446743078566255446896293678400214644707548618686197844716361101547227165300463193730937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P05AtanPositive_exact : atanP q11EdgeS002G016082P05AtanMagnitude = q11EdgeS002G016082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082P05AtanMagnitude q11EdgeS002G016082P05AtanReduced q11EdgeS002G016082P05AtanShifted q11EdgeS002G016082P05AtanPositive
    q11EdgeS002G016082P05AtanReduced_exact q11EdgeS002G016082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P05AtanMagnitude = N3.frac (4584625056021957841) (510227028125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (510227028125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510227028124999999 rfl
  have hInt7 : (1 : Int) * 510227028125000000 < (4584625056021957841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4074398027896957840 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082P05AtanShifted.lo = N3.frac (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb156e8f446757fb
  have hBridge24 : q11EdgeS002G016082P05AtanShifted.hi = N3.frac (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79f4957e053a802a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17136436501341694159961705336555474018152193556145131296816515754049639503376237694410161674006678307078241398648908592901439253558837126708472502717822998339637 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4305423008370976374215538982062729005920032040917772425209443600762958956666708746079388699114740228417333507467772282988387410063556733894873045832532089965102223051653811807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P05AtanShifted.hi) = N3.frac (4305423008370976374215538982062729005920032040917772425209443600762958956666708746079388699114740228417333507467772282988387410063556733894873045832532089965102223051653811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17136436501191518333731969967509208762965789622481588829310020663726328205398317554145085680376404843320351740503126940750942754146238625300632695015300263649227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4305423008373840750798691703382837868638896543584247642288343926024279057038896439800446743078566255446896293678400214644707548618686197844716361101547227165300463193730937249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P05AtanShifted.lo) = N3.frac (4305423008373840750798691703382837868638896543584247642288343926024279057038896439800446743078566255446896293678400214644707548618686197844716361101547227165300463193730937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082P05AtanPositive.lo = N3.frac (4305423008370976374215538982062729005920032040917772425209443600762958956666708746079388699114740228417333507467772282988387410063556733894873045832532089965102223051653811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee5dbe7fec933511
  have hBridge46 : q11EdgeS002G016082P05AtanPositive.hi = N3.frac (4305423008373840750798691703382837868638896543584247642288343926024279057038896439800446743078566255446896293678400214644707548618686197844716361101547227165300463193730937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81a130ef1e8d9c66
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4305423008370976374215538982062729005920032040917772425209443600762958956666708746079388699114740228417333507467772282988387410063556733894873045832532089965102223051653811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4305423008370976374215538982062729005920032040917772425209443600762958956666708746079388699114740228417333507467772282988387410063556733894873045832532089965102223051653811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P05AtanShifted.hi) = q11EdgeS002G016082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4305423008373840750798691703382837868638896543584247642288343926024279057038896439800446743078566255446896293678400214644707548618686197844716361101547227165300463193730937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4305423008373840750798691703382837868638896543584247642288343926024279057038896439800446743078566255446896293678400214644707548618686197844716361101547227165300463193730937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P05AtanShifted.lo) = q11EdgeS002G016082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082P05AtanValue_exact : atanI q11EdgeS002G016082P05AtanArgument = q11EdgeS002G016082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082P05AtanArgument q11EdgeS002G016082P05AtanMagnitude q11EdgeS002G016082P05AtanPositive q11EdgeS002G016082P05AtanValue
    q11EdgeS002G016082P05AtanMagnitude_exact q11EdgeS002G016082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P05AtanArgument = N3.frac (4584625056021957841) (510227028125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (510227028125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510227028124999999 rfl
  have hInt7 : (0 : Int) * 510227028125000000 ≤ (4584625056021957841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4584625056021957841 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P05AtanPositive.lo = N3.frac (4305423008370976374215538982062729005920032040917772425209443600762958956666708746079388699114740228417333507467772282988387410063556733894873045832532089965102223051653811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee5dbe7fec933511
  have hBridge10 : q11EdgeS002G016082P05AtanPositive.hi = N3.frac (4305423008373840750798691703382837868638896543584247642288343926024279057038896439800446743078566255446896293678400214644707548618686197844716361101547227165300463193730937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81a130ef1e8d9c66
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1605244664274 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4305423008370976374215538982062729005920032040917772425209443600762958956666708746079388699114740228417333507467772282988387410063556733894873045832532089965102223051653811807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2629864331257985170115210158637538565442178094513544017046472055075087635513725975248751554988730159510343003194692435302479703720965644959658887762860980160112748749737951232 rfl
  have hInt13 : (4305423008370976374215538982062729005920032040917772425209443600762958956666708746079388699114740228417333507467772282988387410063556733894873045832532089965102223051653811807 : Int) * 1099511627776 < ((1605244664274 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 319133267395649040579672439234445510789794724766653051799025138442719301667245331245586471187676895666890810535826432669724122701222505642084782742407858239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G016082P05AtanPositive.lo) = N3.frac (1605244664274) 1099511627776 := root129_rdn_cert (1605244664274 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1605244664276 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4305423008373840750798691703382837868638896543584247642288343926024279057038896439800446743078566255446896293678400214644707548618686197844716361101547227165300463193730937249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2830282092110056596097322770308384878411063630017999400330890992369075259768619076399339768961876244374513115996808908250529499209311485945104056631530350265878453218101428223 rfl
  have hInt17 : (4305423008373840750798691703382837868638896543584247642288343926024279057038896439800446743078566255446896293678400214644707548618686197844716361101547227165300463193730937249 : Int) * 1099511627776 ≤ (1605244664276 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 118715506543577614597559827563599197820909189262197668514606201148731677412352230094998257214530810802720697733709959721674327212876664656639613873738488134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G016082P05AtanPositive.hi) = N3.frac (1605244664276) 1099511627776 := root129_rup_cert (1605244664276 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082P05AtanValue.lo = N3.frac (802622332137) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G016082P05AtanValue.hi = N3.frac (401311166069) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1605244664274 : Int) * 549755813888 = (802622332137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082P05AtanPositive.lo) = q11EdgeS002G016082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1605244664276 : Int) * 274877906944 = (401311166069 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082P05AtanPositive.hi) = q11EdgeS002G016082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082P05 : EV := ⟨⟨((-345657791687 : Rat) / 549755813888), ((-691315583371 : Rat) / 1099511627776)⟩, ⟨((465276360155 : Rat) / 1099511627776), ((116319090039 : Rat) / 274877906944)⟩, ⟨((802622332137 : Rat) / 549755813888), ((401311166069 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G016082P05AtU_exact : edge q11EdgeS002G016082P05U q11EdgeS002G016082Y = q11EdgeS002G016082P05 := by
  refine q11Edge082_exact q11EdgeS002G016082P05U q11EdgeS002G016082Y q11EdgeS002G016082P05LogArgument q11EdgeS002G016082P05AtanArgument q11EdgeS002G016082P05LogValue q11EdgeS002G016082P05AtanValue q11EdgeS002G016082P05
    q11EdgeS002G016082P05LogArgument_exact q11EdgeS002G016082P05AtanArgument_exact q11EdgeS002G016082P05LogValue_exact q11EdgeS002G016082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P05U = N3.frac (59600125728285451933) (39277274455437522500) := rfl
  have hBridge5 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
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
  have hInt17 : 0 < (39277274455437522500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39277274455437522499 rfl
  have hInt18 : (0 : Int) * 39277274455437522500 ≤ (59600125728285451933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59600125728285451933 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082P05LogValue.lo = N3.frac (465276360155) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G016082P05LogValue.hi = N3.frac (116319090039) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (465276360155 : Int) * (1099511627776 : Int) = (465276360155 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.lo) = N3.frac (465276360155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (116319090039 : Int) * (274877906944 : Int) = (116319090039 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.hi) = N3.frac (116319090039) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082P05AtanValue.lo = N3.frac (802622332137) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G016082P05AtanValue.hi = N3.frac (401311166069) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((465276360155 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-634235267621 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.lo) - (1 : Rat)) = N3.frac (-634235267621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59600125728285451933 : Int) * (-634235267621 : Int) * (43185819971102814338243624960000 : Int) = (-37800501691524371136207186761393 : Int) * 39277274455437522500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.lo) - (1 : Rat))) = N3.frac (-37800501691524371136207186761393) (43185819971102814338243624960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (802622332137 : Int) * (539822749638785179228045312 : Int) = (133093872350730911864765625 : Int) * 15710909782175009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082P05AtanValue.lo) = N3.frac (133093872350730911864765625) (539822749638785179228045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-37800501691524371136207186761393 : Int) * 539822749638785179228045312 + (133093872350730911864765625 : Int) * 43185819971102814338243624960000) * (43185819971102814338243624960000 : Int) = (-27152991903465898187025936761393 : Int) * 43185819971102814338243624960000 * 539822749638785179228045312 := rfl
  have hBridge57 : ((q11EdgeS002G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P05AtanValue.lo)) = N3.frac (-27152991903465898187025936761393) (43185819971102814338243624960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((116319090039 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-158558816905 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.hi) - (1 : Rat)) = N3.frac (-158558816905) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39277274455437522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2159290998555140716912181248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (59600125728285451933 : Int) * (-158558816905 : Int) * (2159290998555140716912181248000 : Int) = (-1890025084573238550523945065473 : Int) * 39277274455437522500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1890025084573238550523945065473) (2159290998555140716912181248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269911374819392589614022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (401311166069 : Int) * (269911374819392589614022656 : Int) = (66546936175448367824453125 : Int) * 15710909782175009 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082P05AtanValue.hi) = N3.frac (66546936175448367824453125) (269911374819392589614022656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2159290998555140716912181248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269911374819392589614022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2159290998555140716912181248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1890025084573238550523945065473 : Int) * 269911374819392589614022656 + (66546936175448367824453125 : Int) * 2159290998555140716912181248000) * (2159290998555140716912181248000 : Int) = (-1357649595169651607928320065473 : Int) * 2159290998555140716912181248000 * 269911374819392589614022656 := rfl
  have hBridge77 : ((q11EdgeS002G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P05AtanValue.hi)) = N3.frac (-1357649595169651607928320065473) (2159290998555140716912181248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43185819971102814338243624960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-691315583374 : Int) * 43185819971102814338243624960000 ≤ (-27152991903465898187025936761393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39143544653328334908412271788032 rfl
  have hInt80 : (-27152991903465898187025936761393 : Int) * 1099511627776 < ((-691315583374 : Int)+1) * 43185819971102814338243624960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4042275317774479429831353171967 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P05AtanValue.lo))) = N3.frac (-691315583374) 1099511627776 := root129_rdn_cert (-691315583374 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2159290998555140716912181248000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-691315583371 : Int)-1) * 2159290998555140716912181248000 < (-1357649595169651607928320065473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644447513611943636777882877951 rfl
  have hInt84 : (-1357649595169651607928320065473 : Int) * 1099511627776 ≤ (-691315583371 : Int) * 2159290998555140716912181248000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514843484943197080134298370048 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P05AtanValue.hi))) = N3.frac (-691315583371) 1099511627776 := root129_rup_cert (-691315583371 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082P05.g.lo = N3.frac (-345657791687) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-691315583374 : Int) * 549755813888 = (-345657791687 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P05AtanValue.lo))) = q11EdgeS002G016082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082P05.g.hi = N3.frac (-691315583371) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-691315583371 : Int) * 1099511627776 = (-691315583371 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P05AtanValue.hi))) = q11EdgeS002G016082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082P05.l.lo = N3.frac (465276360155) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (465276360155 : Int) * 1099511627776 = (465276360155 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.lo) = q11EdgeS002G016082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082P05.l.hi = N3.frac (116319090039) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (116319090039 : Int) * 274877906944 = (116319090039 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P05LogValue.hi) = q11EdgeS002G016082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082P05.a.lo = N3.frac (802622332137) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (802622332137 : Int) * 549755813888 = (802622332137 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G016082P05AtanValue.lo = q11EdgeS002G016082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082P05.a.hi = N3.frac (401311166069) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (401311166069 : Int) * 274877906944 = (401311166069 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G016082P05AtanValue.hi = q11EdgeS002G016082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082P05_exact : edge (q11EdgeS002G016082X - pinnedEdge 5) q11EdgeS002G016082Y = q11EdgeS002G016082P05 := by
  rw [q11EdgeS002G016082P05U_exact]
  exact q11EdgeS002G016082P05AtU_exact

end Li2Lean.P0.Q11Data
end
