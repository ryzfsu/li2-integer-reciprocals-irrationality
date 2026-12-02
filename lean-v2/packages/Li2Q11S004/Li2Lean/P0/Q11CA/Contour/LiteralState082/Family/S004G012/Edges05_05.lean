/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G012.Coordinates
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
def q11EdgeS004G012082P05U : Rat := ((3542989947808796247373 : Rat) / 2778492052468985322500)
def q11EdgeS004G012082P05LogArgument : Rat := ((16203878201155691581187504688226647009401129 : Rat) / 7720018085633314686361760772720429006250000)
def q11EdgeS004G012082P05AtanArgument : Rat := ((272537688292984326721 : Rat) / 146983483975000000000)
theorem q11EdgeS004G012082P05U_exact : q11EdgeS004G012082X - pinnedEdge 5 = q11EdgeS004G012082P05U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 32 - (28 : Int) * 5556984104937970645000) * (2778492052468985322500 : Int) = (3542989947808796247373 : Int) * 5556984104937970645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G012082X - pinnedEdge 5) = N3.frac (3542989947808796247373) (2778492052468985322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082P05U = N3.frac (3542989947808796247373) (2778492052468985322500) := rfl
  have hInt9 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3542989947808796247373 : Int) * 2778492052468985322500 = (3542989947808796247373 : Int) * 2778492052468985322500 := rfl
  have hBridge12 : (q11EdgeS004G012082X - pinnedEdge 5) = q11EdgeS004G012082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082P05LogArgument_exact : q11EdgeS004G012082P05U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082P05LogArgument := by
  have hBridge1 : q11EdgeS004G012082P05U = N3.frac (3542989947808796247373) (2778492052468985322500) := rfl
  have hInt2 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3542989947808796247373 : Int) * (3542989947808796247373 : Int) * (7720018085633314686361760772720429006250000 : Int) = (12552777770274176756881879688226647009401129 : Int) * 2778492052468985322500 * 2778492052468985322500 := rfl
  have hBridge6 : (q11EdgeS004G012082P05U * q11EdgeS004G012082P05U) = N3.frac (12552777770274176756881879688226647009401129) (7720018085633314686361760772720429006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05U ^ 2) = (q11EdgeS004G012082P05U * q11EdgeS004G012082P05U) := pow_two q11EdgeS004G012082P05U
  have hBridge8 : (q11EdgeS004G012082P05U ^ 2) = N3.frac (12552777770274176756881879688226647009401129) (7720018085633314686361760772720429006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt10 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764314116670000000 : Int) * (764314116670000000 : Int) * (1235202893701330349817881723635268641 : Int) = (584176068941042371888900000000000000 : Int) * 1111396820987594129 * 1111396820987594129 := rfl
  have hBridge14 : (q11EdgeS004G012082Y * q11EdgeS004G012082Y) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G012082Y ^ 2) = (q11EdgeS004G012082Y * q11EdgeS004G012082Y) := pow_two q11EdgeS004G012082Y
  have hBridge16 : (q11EdgeS004G012082Y ^ 2) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := hBridge15.trans hBridge14
  have hInt17 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((12552777770274176756881879688226647009401129 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 7720018085633314686361760772720429006250000) * (7720018085633314686361760772720429006250000 : Int) = (16203878201155691581187504688226647009401129 : Int) * 7720018085633314686361760772720429006250000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082P05U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (16203878201155691581187504688226647009401129) (7720018085633314686361760772720429006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082P05LogArgument = N3.frac (16203878201155691581187504688226647009401129) (7720018085633314686361760772720429006250000) := rfl
  have hInt23 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16203878201155691581187504688226647009401129 : Int) * 7720018085633314686361760772720429006250000 = (16203878201155691581187504688226647009401129 : Int) * 7720018085633314686361760772720429006250000 := rfl
  have hBridge26 : ((q11EdgeS004G012082P05U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082P05AtanArgument_exact : q11EdgeS004G012082P05U / q11EdgeS004G012082Y = q11EdgeS004G012082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G012082P05U = N3.frac (3542989947808796247373) (2778492052468985322500) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146983483975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3542989947808796247373 : Int) * 1111396820987594129 * (146983483975000000000 : Int) = (272537688292984326721 : Int) * 2778492052468985322500 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082P05U / q11EdgeS004G012082Y) = N3.frac (272537688292984326721) (146983483975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082P05AtanArgument = N3.frac (272537688292984326721) (146983483975000000000) := rfl
  have hInt10 : (146983483975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (146983483975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272537688292984326721 : Int) * 146983483975000000000 = (272537688292984326721 : Int) * 146983483975000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082P05U / q11EdgeS004G012082Y) = q11EdgeS004G012082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082P05LogK : Int := 1
def q11EdgeS004G012082P05LogDown : Rat := ((144238267155 : Rat) / 137438953472)
def q11EdgeS004G012082P05LogUp : Rat := ((1153906137241 : Rat) / 1099511627776)
def q11EdgeS004G012082P05LogY : Rat := ((6799313683 : Rat) / 281677220627)
theorem q11EdgeS004G012082P05LogK_exact : logRed q11EdgeS004G012082P05LogArgument = q11EdgeS004G012082P05LogK := by
  have hBridge1 : q11EdgeS004G012082P05LogArgument = N3.frac (16203878201155691581187504688226647009401129) (7720018085633314686361760772720429006250000) := rfl
  have hInt2 : (7720018085633314686361760772720429006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1860122621018616641542353564964035990514969 : Int) * 16203878201155691581187504688226647009401129 + (-3904291422100665577350187250854351676597920 : Int) * 7720018085633314686361760772720429006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082P05LogArgument.num = (16203878201155691581187504688226647009401129 : Int) ∧ q11EdgeS004G012082P05LogArgument.den = (7720018085633314686361760772720429006250000 : Nat) := N3.canonical hInt2 (1860122621018616641542353564964035990514969) (-3904291422100665577350187250854351676597920) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 16203878201155691581187504688226647009401129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16203878201155691581187504688226647009401129 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16203878201155691581187504688226647009401129 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 7720018085633314686361760772720429006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7720018085633314686361760772720429006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7720018085633314686361760772720429006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15440036171266629372723521545440858012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16203878201155691581187504688226647009401129 : Int) * 1 * (15440036171266629372723521545440858012500000 : Int) = (16203878201155691581187504688226647009401129 : Int) * 7720018085633314686361760772720429006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082P05LogArgument / pow2z (1 : Int)) = N3.frac (16203878201155691581187504688226647009401129) (15440036171266629372723521545440858012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (15440036171266629372723521545440858012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15440036171266629372723521545440858012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (16203878201155691581187504688226647009401129 : Int) * 3 ≤ (4 : Int) * 15440036171266629372723521545440858012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13148510081599442747331572117083491021796613 rfl
  have hBridge42 : (q11EdgeS004G012082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (15440036171266629372723521545440858012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15440036171266629372723521545440858012499999 rfl
  have hInt45 : (2 : Int) * 15440036171266629372723521545440858012500000 ≤ (16203878201155691581187504688226647009401129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17731562260933815998115470973798225003203387 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G012082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G012082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16203878201155691581187504688226647009401129 : Int) - (Nat.log2 7720018085633314686361760772720429006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G012082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G012082P05LogDown_exact : rdn (q11EdgeS004G012082P05LogArgument / pow2z q11EdgeS004G012082P05LogK) = q11EdgeS004G012082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G012082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P05LogArgument = N3.frac (16203878201155691581187504688226647009401129) (7720018085633314686361760772720429006250000) := rfl
  have hInt10 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15440036171266629372723521545440858012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16203878201155691581187504688226647009401129 : Int) * 1 * (15440036171266629372723521545440858012500000 : Int) = (16203878201155691581187504688226647009401129 : Int) * 7720018085633314686361760772720429006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P05LogArgument / pow2z q11EdgeS004G012082P05LogK) = N3.frac (16203878201155691581187504688226647009401129) (15440036171266629372723521545440858012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15440036171266629372723521545440858012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1153906137240 : Int) * 15440036171266629372723521545440858012500000 ≤ (16203878201155691581187504688226647009401129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4581837244369573834136434050019086222159104 rfl
  have hInt18 : (16203878201155691581187504688226647009401129 : Int) * 1099511627776 < ((1153906137240 : Int)+1) * 15440036171266629372723521545440858012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10858198926897055538587087495421771790340895 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082P05LogArgument / pow2z q11EdgeS004G012082P05LogK)) = N3.frac (1153906137240) 1099511627776 := root129_rdn_cert (1153906137240 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P05LogDown = N3.frac (144238267155) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153906137240 : Int) * 137438953472 = (144238267155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082P05LogArgument / pow2z q11EdgeS004G012082P05LogK)) = q11EdgeS004G012082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P05LogUp_exact : rup (q11EdgeS004G012082P05LogArgument / pow2z q11EdgeS004G012082P05LogK) = q11EdgeS004G012082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G012082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P05LogArgument = N3.frac (16203878201155691581187504688226647009401129) (7720018085633314686361760772720429006250000) := rfl
  have hInt10 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15440036171266629372723521545440858012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16203878201155691581187504688226647009401129 : Int) * 1 * (15440036171266629372723521545440858012500000 : Int) = (16203878201155691581187504688226647009401129 : Int) * 7720018085633314686361760772720429006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P05LogArgument / pow2z q11EdgeS004G012082P05LogK) = N3.frac (16203878201155691581187504688226647009401129) (15440036171266629372723521545440858012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15440036171266629372723521545440858012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1153906137241 : Int)-1) * 15440036171266629372723521545440858012500000 < (16203878201155691581187504688226647009401129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581837244369573834136434050019086222159103 rfl
  have hInt18 : (16203878201155691581187504688226647009401129 : Int) * 1099511627776 ≤ (1153906137241 : Int) * 15440036171266629372723521545440858012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10858198926897055538587087495421771790340896 rfl
  have hBridge19 : (rup (q11EdgeS004G012082P05LogArgument / pow2z q11EdgeS004G012082P05LogK)) = N3.frac (1153906137241) 1099511627776 := root129_rup_cert (1153906137241 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P05LogUp = N3.frac (1153906137241) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153906137241 : Int) * 1099511627776 = (1153906137241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082P05LogArgument / pow2z q11EdgeS004G012082P05LogK)) = q11EdgeS004G012082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P05LogY_exact : logCoordinate q11EdgeS004G012082P05LogDown = q11EdgeS004G012082P05LogY := by
  have hBridge1 : q11EdgeS004G012082P05LogDown = N3.frac (144238267155) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((144238267155 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (6799313683 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082P05LogDown - (1 : Rat)) = N3.frac (6799313683) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((144238267155 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (281677220627 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082P05LogDown + (1 : Rat)) = N3.frac (281677220627) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6799313683 : Int) * 137438953472 * (281677220627 : Int) = (6799313683 : Int) * 137438953472 * (281677220627 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082P05LogDown - (1 : Rat)) / (q11EdgeS004G012082P05LogDown + (1 : Rat))) = N3.frac (6799313683) (281677220627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082P05LogDown = ((q11EdgeS004G012082P05LogDown - (1 : Rat)) / (q11EdgeS004G012082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082P05LogDown = N3.frac (6799313683) (281677220627) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt23 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6799313683 : Int) * 281677220627 = (6799313683 : Int) * 281677220627 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082P05LogDown = q11EdgeS004G012082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082P05LogH0 : Rat := ((10896948017915666609360807843462393432944089359882318890106164044992200350804852327369644609756529288219028174086389452 : Rat) / 10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785)
def q11EdgeS004G012082P05LogH1 : Rat := ((45787577518438826623146947663105497813498872110519314299983715985523251032660462629516488724803 : Rat) / 137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665)
def q11EdgeS004G012082P05LogH2 : Rat := ((346277594303843493115840527354335859719681480392041788980526952437902432 : Rat) / 1730667346836110373187419883221781595125488410273229309968082582675512385)
def q11EdgeS004G012082P05LogH3 : Rat := ((623503606355725720079352530910910371940340932319 : Rat) / 4362547230459736007775825190429957920598815294213)
def q11EdgeS004G012082P05LogH4 : Rat := ((873178698820706456224820 : Rat) / 7854863605395011793039771)
def q11EdgeS004G012082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P05LogP1 : Rat := ((46230666559831024489 : Rat) / 79342056620151634273129)
def q11EdgeS004G012082P05LogP2 : Rat := ((2137274530566278532588335328403317711121 : Rat) / 6295161948715347774568290318080747360171450641)
def q11EdgeS004G012082P05LogP3 : Rat := ((98807626169429003764227702278469434185821051389427978642169 : Rat) / 499471095767997221699111077408883577236793191998045976902765536125689)
def q11EdgeS004G012082P05LogP4 : Rat := ((4567942419007306269494319521461591379483697869673839608627830741479882407076641 : Rat) / 39629063960553614884609289114177279850678116700701181294765954842765045649291510842299310881)
def q11EdgeS004G012082P05LogP5 : Rat := ((211179022837634711944319049921168288559145013298452162137696393694274076801207302409869274570861449 : Rat) / 3144251436561855483028786180796464507394077964781004713873862758053290935917730031316614637007686360772498035616649)
def q11EdgeS004G012082P05LogP6 : Rat := ((9762946989237631303682993287679396319016232027211230689553691033788199325361099063246213636532943548563634820945024561 : Rat) / 249471375507683852147845273257643256829389574408220589966815641799028156216026241768711460788026947878956948785636686571230690924405724721)
theorem q11EdgeS004G012082P05LogH6_exact : hsum (q11EdgeS004G012082P05LogY ^ 2) 6 0 = q11EdgeS004G012082P05LogH6 := by
  have hBridge1 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt2 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge6 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge8 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082P05LogH5_exact : hsum (q11EdgeS004G012082P05LogY ^ 2) 5 1 = q11EdgeS004G012082P05LogH5 := by
  have hBridge1 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt2 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge6 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge8 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46230666559831024489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79342056620151634273129 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH6)) = q11EdgeS004G012082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P05LogY ^ 2) 5 0 q11EdgeS004G012082P05LogH6 q11EdgeS004G012082P05LogH5 q11EdgeS004G012082P05LogH6_exact hBridge32
theorem q11EdgeS004G012082P05LogH4_exact : hsum (q11EdgeS004G012082P05LogY ^ 2) 4 2 = q11EdgeS004G012082P05LogH4 := by
  have hBridge1 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt2 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge6 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge8 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P05LogH4 = N3.frac (873178698820706456224820) (7854863605395011793039771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872762622821667977004419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46230666559831024489 : Int) * (1 : Int) * (872762622821667977004419 : Int) = (46230666559831024489 : Int) * 79342056620151634273129 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH5) = N3.frac (46230666559831024489) (872762622821667977004419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872762622821667977004419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7854863605395011793039771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 872762622821667977004419 + (46230666559831024489 : Int) * 9) * (7854863605395011793039771 : Int) = (873178698820706456224820 : Int) * 9 * 872762622821667977004419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH5)) = N3.frac (873178698820706456224820) (7854863605395011793039771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7854863605395011793039771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7854863605395011793039771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (873178698820706456224820 : Int) * 7854863605395011793039771 = (873178698820706456224820 : Int) * 7854863605395011793039771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH5)) = q11EdgeS004G012082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P05LogY ^ 2) 4 1 q11EdgeS004G012082P05LogH5 q11EdgeS004G012082P05LogH4 q11EdgeS004G012082P05LogH5_exact hBridge32
theorem q11EdgeS004G012082P05LogH3_exact : hsum (q11EdgeS004G012082P05LogY ^ 2) 3 3 = q11EdgeS004G012082P05LogH3 := by
  have hBridge1 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt2 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge6 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge8 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P05LogH3 = N3.frac (623503606355725720079352530910910371940340932319) (4362547230459736007775825190429957920598815294213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P05LogH4 = N3.frac (873178698820706456224820) (7854863605395011793039771) := rfl
  have hInt19 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7854863605395011793039771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (623221032922819429682260741489993988656973613459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46230666559831024489 : Int) * (873178698820706456224820 : Int) * (623221032922819429682260741489993988656973613459 : Int) = (40367633272327199584541345845197611909616980 : Int) * 79342056620151634273129 * 7854863605395011793039771 := rfl
  have hBridge23 : ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH4) = N3.frac (40367633272327199584541345845197611909616980) (623221032922819429682260741489993988656973613459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (623221032922819429682260741489993988656973613459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4362547230459736007775825190429957920598815294213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 623221032922819429682260741489993988656973613459 + (40367633272327199584541345845197611909616980 : Int) * 7) * (4362547230459736007775825190429957920598815294213 : Int) = (623503606355725720079352530910910371940340932319 : Int) * 7 * 623221032922819429682260741489993988656973613459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH4)) = N3.frac (623503606355725720079352530910910371940340932319) (4362547230459736007775825190429957920598815294213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4362547230459736007775825190429957920598815294213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4362547230459736007775825190429957920598815294213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (623503606355725720079352530910910371940340932319 : Int) * 4362547230459736007775825190429957920598815294213 = (623503606355725720079352530910910371940340932319 : Int) * 4362547230459736007775825190429957920598815294213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH4)) = q11EdgeS004G012082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P05LogY ^ 2) 3 2 q11EdgeS004G012082P05LogH4 q11EdgeS004G012082P05LogH3 q11EdgeS004G012082P05LogH4_exact hBridge32
theorem q11EdgeS004G012082P05LogH2_exact : hsum (q11EdgeS004G012082P05LogY ^ 2) 2 4 = q11EdgeS004G012082P05LogH2 := by
  have hBridge1 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt2 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge6 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge8 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P05LogH2 = N3.frac (346277594303843493115840527354335859719681480392041788980526952437902432) (1730667346836110373187419883221781595125488410273229309968082582675512385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P05LogH3 = N3.frac (623503606355725720079352530910910371940340932319) (4362547230459736007775825190429957920598815294213) := rfl
  have hInt19 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4362547230459736007775825190429957920598815294213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346133469367222074637483976644356319025097682054645861993616516535102477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46230666559831024489 : Int) * (623503606355725720079352530910910371940340932319 : Int) * (346133469367222074637483976644356319025097682054645861993616516535102477 : Int) = (28824987324283695671310141995908138916759667479185397382087180559991 : Int) * 79342056620151634273129 * 4362547230459736007775825190429957920598815294213 := rfl
  have hBridge23 : ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH3) = N3.frac (28824987324283695671310141995908138916759667479185397382087180559991) (346133469367222074637483976644356319025097682054645861993616516535102477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (346133469367222074637483976644356319025097682054645861993616516535102477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1730667346836110373187419883221781595125488410273229309968082582675512385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 346133469367222074637483976644356319025097682054645861993616516535102477 + (28824987324283695671310141995908138916759667479185397382087180559991 : Int) * 5) * (1730667346836110373187419883221781595125488410273229309968082582675512385 : Int) = (346277594303843493115840527354335859719681480392041788980526952437902432 : Int) * 5 * 346133469367222074637483976644356319025097682054645861993616516535102477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH3)) = N3.frac (346277594303843493115840527354335859719681480392041788980526952437902432) (1730667346836110373187419883221781595125488410273229309968082582675512385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1730667346836110373187419883221781595125488410273229309968082582675512385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1730667346836110373187419883221781595125488410273229309968082582675512385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346277594303843493115840527354335859719681480392041788980526952437902432 : Int) * 1730667346836110373187419883221781595125488410273229309968082582675512385 = (346277594303843493115840527354335859719681480392041788980526952437902432 : Int) * 1730667346836110373187419883221781595125488410273229309968082582675512385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH3)) = q11EdgeS004G012082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P05LogY ^ 2) 2 3 q11EdgeS004G012082P05LogH3 q11EdgeS004G012082P05LogH2 q11EdgeS004G012082P05LogH3_exact hBridge32
theorem q11EdgeS004G012082P05LogH1_exact : hsum (q11EdgeS004G012082P05LogY ^ 2) 1 5 = q11EdgeS004G012082P05LogH1 := by
  have hBridge1 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt2 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge6 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge8 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P05LogH1 = N3.frac (45787577518438826623146947663105497813498872110519314299983715985523251032660462629516488724803) (137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P05LogH2 = N3.frac (346277594303843493115840527354335859719681480392041788980526952437902432) (1730667346836110373187419883221781595125488410273229309968082582675512385) := rfl
  have hInt19 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1730667346836110373187419883221781595125488410273229309968082582675512385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46230666559831024489 : Int) * (346277594303843493115840527354335859719681480392041788980526952437902432 : Int) * (137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665 : Int) = (16008643999401431423218736230739585965647321209449904529038142129623307728767606660784657248 : Int) * 79342056620151634273129 * 1730667346836110373187419883221781595125488410273229309968082582675512385 := rfl
  have hBridge23 : ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH2) = N3.frac (16008643999401431423218736230739585965647321209449904529038142129623307728767606660784657248) (137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665 + (16008643999401431423218736230739585965647321209449904529038142129623307728767606660784657248 : Int) * 3) * (137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665 : Int) = (45787577518438826623146947663105497813498872110519314299983715985523251032660462629516488724803 : Int) * 3 * 137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH2)) = N3.frac (45787577518438826623146947663105497813498872110519314299983715985523251032660462629516488724803) (137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45787577518438826623146947663105497813498872110519314299983715985523251032660462629516488724803 : Int) * 137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665 = (45787577518438826623146947663105497813498872110519314299983715985523251032660462629516488724803 : Int) * 137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH2)) = q11EdgeS004G012082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P05LogY ^ 2) 1 4 q11EdgeS004G012082P05LogH2 q11EdgeS004G012082P05LogH1 q11EdgeS004G012082P05LogH2_exact hBridge32
theorem q11EdgeS004G012082P05LogH0_exact : hsum (q11EdgeS004G012082P05LogY ^ 2) 0 6 = q11EdgeS004G012082P05LogH0 := by
  have hBridge1 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt2 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge6 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge8 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P05LogH0 = N3.frac (10896948017915666609360807843462393432944089359882318890106164044992200350804852327369644609756529288219028174086389452) (10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P05LogH1 = N3.frac (45787577518438826623146947663105497813498872110519314299983715985523251032660462629516488724803) (137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665) := rfl
  have hInt19 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46230666559831024489 : Int) * (45787577518438826623146947663105497813498872110519314299983715985523251032660462629516488724803 : Int) * (10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785 : Int) = (2116790228837360666063727002643914823609211916137556533229588337547257849917768857574892524896048142322480674700667 : Int) * 79342056620151634273129 * 137314706623318275575171186780624274682599674367929593186364033530180883174795085068567112202665 := rfl
  have hBridge23 : ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH1) = N3.frac (2116790228837360666063727002643914823609211916137556533229588337547257849917768857574892524896048142322480674700667) (10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785 + (2116790228837360666063727002643914823609211916137556533229588337547257849917768857574892524896048142322480674700667 : Int) * 1) * (10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785 : Int) = (10896948017915666609360807843462393432944089359882318890106164044992200350804852327369644609756529288219028174086389452 : Int) * 1 * 10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH1)) = N3.frac (10896948017915666609360807843462393432944089359882318890106164044992200350804852327369644609756529288219028174086389452) (10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10896948017915666609360807843462393432944089359882318890106164044992200350804852327369644609756529288219028174086389452 : Int) * 10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785 = (10896948017915666609360807843462393432944089359882318890106164044992200350804852327369644609756529288219028174086389452 : Int) * 10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P05LogY ^ 2) * q11EdgeS004G012082P05LogH1)) = q11EdgeS004G012082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P05LogY ^ 2) 0 5 q11EdgeS004G012082P05LogH1 q11EdgeS004G012082P05LogH0 q11EdgeS004G012082P05LogH1_exact hBridge32
theorem q11EdgeS004G012082P05LogP0_exact : (q11EdgeS004G012082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P05LogP0 := by
  have hBridge1 : q11EdgeS004G012082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082P05LogP1_exact : (q11EdgeS004G012082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P05LogP1 := by
  have hBridge1 : q11EdgeS004G012082P05LogP1 = N3.frac (46230666559831024489) (79342056620151634273129) := rfl
  have hBridge2 : q11EdgeS004G012082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt4 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge8 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge10 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (46230666559831024489 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 1 * 79342056620151634273129 := rfl
  have hBridge15 : (q11EdgeS004G012082P05LogP0 * (q11EdgeS004G012082P05LogY ^ 2)) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46230666559831024489 : Int) * 79342056620151634273129 = (46230666559831024489 : Int) * 79342056620151634273129 := rfl
  have hBridge19 : (q11EdgeS004G012082P05LogP0 * (q11EdgeS004G012082P05LogY ^ 2)) = q11EdgeS004G012082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P05LogY ^ 2) 0 q11EdgeS004G012082P05LogP0 q11EdgeS004G012082P05LogP1 q11EdgeS004G012082P05LogP0_exact hBridge19
theorem q11EdgeS004G012082P05LogP2_exact : (q11EdgeS004G012082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P05LogP2 := by
  have hBridge1 : q11EdgeS004G012082P05LogP2 = N3.frac (2137274530566278532588335328403317711121) (6295161948715347774568290318080747360171450641) := rfl
  have hBridge2 : q11EdgeS004G012082P05LogP1 = N3.frac (46230666559831024489) (79342056620151634273129) := rfl
  have hBridge3 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt4 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge8 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge10 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge9.trans hBridge8
  have hInt11 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6295161948715347774568290318080747360171450641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46230666559831024489 : Int) * (46230666559831024489 : Int) * (6295161948715347774568290318080747360171450641 : Int) = (2137274530566278532588335328403317711121 : Int) * 79342056620151634273129 * 79342056620151634273129 := rfl
  have hBridge15 : (q11EdgeS004G012082P05LogP1 * (q11EdgeS004G012082P05LogY ^ 2)) = N3.frac (2137274530566278532588335328403317711121) (6295161948715347774568290318080747360171450641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6295161948715347774568290318080747360171450641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6295161948715347774568290318080747360171450641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2137274530566278532588335328403317711121 : Int) * 6295161948715347774568290318080747360171450641 = (2137274530566278532588335328403317711121 : Int) * 6295161948715347774568290318080747360171450641 := rfl
  have hBridge19 : (q11EdgeS004G012082P05LogP1 * (q11EdgeS004G012082P05LogY ^ 2)) = q11EdgeS004G012082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P05LogY ^ 2) 1 q11EdgeS004G012082P05LogP1 q11EdgeS004G012082P05LogP2 q11EdgeS004G012082P05LogP1_exact hBridge19
theorem q11EdgeS004G012082P05LogP3_exact : (q11EdgeS004G012082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P05LogP3 := by
  have hBridge1 : q11EdgeS004G012082P05LogP3 = N3.frac (98807626169429003764227702278469434185821051389427978642169) (499471095767997221699111077408883577236793191998045976902765536125689) := rfl
  have hBridge2 : q11EdgeS004G012082P05LogP2 = N3.frac (2137274530566278532588335328403317711121) (6295161948715347774568290318080747360171450641) := rfl
  have hBridge3 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt4 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge8 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge10 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge9.trans hBridge8
  have hInt11 : (6295161948715347774568290318080747360171450641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (499471095767997221699111077408883577236793191998045976902765536125689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2137274530566278532588335328403317711121 : Int) * (46230666559831024489 : Int) * (499471095767997221699111077408883577236793191998045976902765536125689 : Int) = (98807626169429003764227702278469434185821051389427978642169 : Int) * 6295161948715347774568290318080747360171450641 * 79342056620151634273129 := rfl
  have hBridge15 : (q11EdgeS004G012082P05LogP2 * (q11EdgeS004G012082P05LogY ^ 2)) = N3.frac (98807626169429003764227702278469434185821051389427978642169) (499471095767997221699111077408883577236793191998045976902765536125689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (499471095767997221699111077408883577236793191998045976902765536125689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499471095767997221699111077408883577236793191998045976902765536125689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98807626169429003764227702278469434185821051389427978642169 : Int) * 499471095767997221699111077408883577236793191998045976902765536125689 = (98807626169429003764227702278469434185821051389427978642169 : Int) * 499471095767997221699111077408883577236793191998045976902765536125689 := rfl
  have hBridge19 : (q11EdgeS004G012082P05LogP2 * (q11EdgeS004G012082P05LogY ^ 2)) = q11EdgeS004G012082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P05LogY ^ 2) 2 q11EdgeS004G012082P05LogP2 q11EdgeS004G012082P05LogP3 q11EdgeS004G012082P05LogP2_exact hBridge19
theorem q11EdgeS004G012082P05LogP4_exact : (q11EdgeS004G012082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P05LogP4 := by
  have hBridge1 : q11EdgeS004G012082P05LogP4 = N3.frac (4567942419007306269494319521461591379483697869673839608627830741479882407076641) (39629063960553614884609289114177279850678116700701181294765954842765045649291510842299310881) := rfl
  have hBridge2 : q11EdgeS004G012082P05LogP3 = N3.frac (98807626169429003764227702278469434185821051389427978642169) (499471095767997221699111077408883577236793191998045976902765536125689) := rfl
  have hBridge3 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt4 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge8 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge10 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge9.trans hBridge8
  have hInt11 : (499471095767997221699111077408883577236793191998045976902765536125689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39629063960553614884609289114177279850678116700701181294765954842765045649291510842299310881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98807626169429003764227702278469434185821051389427978642169 : Int) * (46230666559831024489 : Int) * (39629063960553614884609289114177279850678116700701181294765954842765045649291510842299310881 : Int) = (4567942419007306269494319521461591379483697869673839608627830741479882407076641 : Int) * 499471095767997221699111077408883577236793191998045976902765536125689 * 79342056620151634273129 := rfl
  have hBridge15 : (q11EdgeS004G012082P05LogP3 * (q11EdgeS004G012082P05LogY ^ 2)) = N3.frac (4567942419007306269494319521461591379483697869673839608627830741479882407076641) (39629063960553614884609289114177279850678116700701181294765954842765045649291510842299310881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39629063960553614884609289114177279850678116700701181294765954842765045649291510842299310881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39629063960553614884609289114177279850678116700701181294765954842765045649291510842299310881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4567942419007306269494319521461591379483697869673839608627830741479882407076641 : Int) * 39629063960553614884609289114177279850678116700701181294765954842765045649291510842299310881 = (4567942419007306269494319521461591379483697869673839608627830741479882407076641 : Int) * 39629063960553614884609289114177279850678116700701181294765954842765045649291510842299310881 := rfl
  have hBridge19 : (q11EdgeS004G012082P05LogP3 * (q11EdgeS004G012082P05LogY ^ 2)) = q11EdgeS004G012082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P05LogY ^ 2) 3 q11EdgeS004G012082P05LogP3 q11EdgeS004G012082P05LogP4 q11EdgeS004G012082P05LogP3_exact hBridge19
theorem q11EdgeS004G012082P05LogP5_exact : (q11EdgeS004G012082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P05LogP5 := by
  have hBridge1 : q11EdgeS004G012082P05LogP5 = N3.frac (211179022837634711944319049921168288559145013298452162137696393694274076801207302409869274570861449) (3144251436561855483028786180796464507394077964781004713873862758053290935917730031316614637007686360772498035616649) := rfl
  have hBridge2 : q11EdgeS004G012082P05LogP4 = N3.frac (4567942419007306269494319521461591379483697869673839608627830741479882407076641) (39629063960553614884609289114177279850678116700701181294765954842765045649291510842299310881) := rfl
  have hBridge3 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt4 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge8 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge10 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge9.trans hBridge8
  have hInt11 : (39629063960553614884609289114177279850678116700701181294765954842765045649291510842299310881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3144251436561855483028786180796464507394077964781004713873862758053290935917730031316614637007686360772498035616649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4567942419007306269494319521461591379483697869673839608627830741479882407076641 : Int) * (46230666559831024489 : Int) * (3144251436561855483028786180796464507394077964781004713873862758053290935917730031316614637007686360772498035616649 : Int) = (211179022837634711944319049921168288559145013298452162137696393694274076801207302409869274570861449 : Int) * 39629063960553614884609289114177279850678116700701181294765954842765045649291510842299310881 * 79342056620151634273129 := rfl
  have hBridge15 : (q11EdgeS004G012082P05LogP4 * (q11EdgeS004G012082P05LogY ^ 2)) = N3.frac (211179022837634711944319049921168288559145013298452162137696393694274076801207302409869274570861449) (3144251436561855483028786180796464507394077964781004713873862758053290935917730031316614637007686360772498035616649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3144251436561855483028786180796464507394077964781004713873862758053290935917730031316614637007686360772498035616649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3144251436561855483028786180796464507394077964781004713873862758053290935917730031316614637007686360772498035616649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (211179022837634711944319049921168288559145013298452162137696393694274076801207302409869274570861449 : Int) * 3144251436561855483028786180796464507394077964781004713873862758053290935917730031316614637007686360772498035616649 = (211179022837634711944319049921168288559145013298452162137696393694274076801207302409869274570861449 : Int) * 3144251436561855483028786180796464507394077964781004713873862758053290935917730031316614637007686360772498035616649 := rfl
  have hBridge19 : (q11EdgeS004G012082P05LogP4 * (q11EdgeS004G012082P05LogY ^ 2)) = q11EdgeS004G012082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P05LogY ^ 2) 4 q11EdgeS004G012082P05LogP4 q11EdgeS004G012082P05LogP5 q11EdgeS004G012082P05LogP4_exact hBridge19
theorem q11EdgeS004G012082P05LogP6_exact : (q11EdgeS004G012082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P05LogP6 := by
  have hBridge1 : q11EdgeS004G012082P05LogP6 = N3.frac (9762946989237631303682993287679396319016232027211230689553691033788199325361099063246213636532943548563634820945024561) (249471375507683852147845273257643256829389574408220589966815641799028156216026241768711460788026947878956948785636686571230690924405724721) := rfl
  have hBridge2 : q11EdgeS004G012082P05LogP5 = N3.frac (211179022837634711944319049921168288559145013298452162137696393694274076801207302409869274570861449) (3144251436561855483028786180796464507394077964781004713873862758053290935917730031316614637007686360772498035616649) := rfl
  have hBridge3 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hInt4 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge8 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge10 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge9.trans hBridge8
  have hInt11 : (3144251436561855483028786180796464507394077964781004713873862758053290935917730031316614637007686360772498035616649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (249471375507683852147845273257643256829389574408220589966815641799028156216026241768711460788026947878956948785636686571230690924405724721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211179022837634711944319049921168288559145013298452162137696393694274076801207302409869274570861449 : Int) * (46230666559831024489 : Int) * (249471375507683852147845273257643256829389574408220589966815641799028156216026241768711460788026947878956948785636686571230690924405724721 : Int) = (9762946989237631303682993287679396319016232027211230689553691033788199325361099063246213636532943548563634820945024561 : Int) * 3144251436561855483028786180796464507394077964781004713873862758053290935917730031316614637007686360772498035616649 * 79342056620151634273129 := rfl
  have hBridge15 : (q11EdgeS004G012082P05LogP5 * (q11EdgeS004G012082P05LogY ^ 2)) = N3.frac (9762946989237631303682993287679396319016232027211230689553691033788199325361099063246213636532943548563634820945024561) (249471375507683852147845273257643256829389574408220589966815641799028156216026241768711460788026947878956948785636686571230690924405724721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (249471375507683852147845273257643256829389574408220589966815641799028156216026241768711460788026947878956948785636686571230690924405724721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (249471375507683852147845273257643256829389574408220589966815641799028156216026241768711460788026947878956948785636686571230690924405724721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9762946989237631303682993287679396319016232027211230689553691033788199325361099063246213636532943548563634820945024561 : Int) * 249471375507683852147845273257643256829389574408220589966815641799028156216026241768711460788026947878956948785636686571230690924405724721 = (9762946989237631303682993287679396319016232027211230689553691033788199325361099063246213636532943548563634820945024561 : Int) * 249471375507683852147845273257643256829389574408220589966815641799028156216026241768711460788026947878956948785636686571230690924405724721 := rfl
  have hBridge19 : (q11EdgeS004G012082P05LogP5 * (q11EdgeS004G012082P05LogY ^ 2)) = q11EdgeS004G012082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P05LogY ^ 2) 5 q11EdgeS004G012082P05LogP5 q11EdgeS004G012082P05LogP6 q11EdgeS004G012082P05LogP5_exact hBridge19
def q11EdgeS004G012082P05LogPositive : QI := ⟨((815215196463 : Rat) / 1099511627776), ((815215196465 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082P05LogPositive_exact : logPos q11EdgeS004G012082P05LogArgument q11EdgeS004G012082P05LogK = q11EdgeS004G012082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082P05LogArgument q11EdgeS004G012082P05LogK q11EdgeS004G012082P05LogDown q11EdgeS004G012082P05LogUp q11EdgeS004G012082P05LogY q11EdgeS004G012082P05LogH0 q11EdgeS004G012082P05LogP6 q11EdgeS004G012082P05LogPositive
    q11EdgeS004G012082P05LogDown_exact q11EdgeS004G012082P05LogUp_exact q11EdgeS004G012082P05LogY_exact q11EdgeS004G012082P05LogH0_exact q11EdgeS004G012082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P05LogDown = N3.frac (144238267155) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G012082P05LogUp = N3.frac (1153906137241) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082P05LogY = N3.frac (6799313683) (281677220627) := rfl
  have hBridge7 : q11EdgeS004G012082P05LogH0 = N3.frac (10896948017915666609360807843462393432944089359882318890106164044992200350804852327369644609756529288219028174086389452) (10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785) := rfl
  have hBridge8 : q11EdgeS004G012082P05LogP6 = N3.frac (9762946989237631303682993287679396319016232027211230689553691033788199325361099063246213636532943548563634820945024561) (249471375507683852147845273257643256829389574408220589966815641799028156216026241768711460788026947878956948785636686571230690924405724721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (144238267155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144238267154 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (281677220627 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281677220626 rfl
  have hInt15 : (0 : Int) * 281677220627 ≤ (6799313683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6799313683 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G012082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6799313683 : Int) * (10896948017915666609360807843462393432944089359882318890106164044992200350804852327369644609756529288219028174086389452 : Int) * (3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195 : Int) = (74091767761153721117093156653987573764546089758622562099268214513758095473504832492278819993964764887977888965028093825050471716 : Int) * 281677220627 * 10894831227686829248694744116459749518120480147966181333572934456654653092954934558512069717231633240076705693411688785 := rfl
  have hBridge21 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogH0) = N3.frac (74091767761153721117093156653987573764546089758622562099268214513758095473504832492278819993964764887977888965028093825050471716) (3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (74091767761153721117093156653987573764546089758622562099268214513758095473504832492278819993964764887977888965028093825050471716 : Int) * (3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195 : Int) = (148183535522307442234186313307975147529092179517245124198536429027516190947009664984557639987929529775955777930056187650100943432 : Int) * 1 * 3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogH0)) = N3.frac (148183535522307442234186313307975147529092179517245124198536429027516190947009664984557639987929529775955777930056187650100943432) (3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (249471375507683852147845273257643256829389574408220589966815641799028156216026241768711460788026947878956948785636686571230690924405724721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (70270403678999028555213860858052282667990791648317984082566832143659457152646645175906980845892525877722386153726524691989795478427477901098945020067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6799313683 : Int) * (9762946989237631303682993287679396319016232027211230689553691033788199325361099063246213636532943548563634820945024561 : Int) * (70270403678999028555213860858052282667990791648317984082566832143659457152646645175906980845892525877722386153726524691989795478427477901098945020067 : Int) = (66381339050327080261640904555315674709066899521720149158751936609190518996859089776648462776819631750015297234266760488378368163 : Int) * 281677220627 * 249471375507683852147845273257643256829389574408220589966815641799028156216026241768711460788026947878956948785636686571230690924405724721 := rfl
  have hBridge31 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogP6) = N3.frac (66381339050327080261640904555315674709066899521720149158751936609190518996859089776648462776819631750015297234266760488378368163) (70270403678999028555213860858052282667990791648317984082566832143659457152646645175906980845892525877722386153726524691989795478427477901098945020067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (281677220627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6799313683 : Int) * (6799313683 : Int) * (79342056620151634273129 : Int) = (46230666559831024489 : Int) * 281677220627 * 281677220627 := rfl
  have hBridge36 : (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) = N3.frac (46230666559831024489) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G012082P05LogY ^ 2) = (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogY) := pow_two q11EdgeS004G012082P05LogY
  have hBridge38 : (q11EdgeS004G012082P05LogY ^ 2) = N3.frac (46230666559831024489) (79342056620151634273129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 79342056620151634273129 - (46230666559831024489 : Int) * 1) * (79342056620151634273129 : Int) = (79295825953591803248640 : Int) * 1 * 79342056620151634273129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G012082P05LogY ^ 2)) = N3.frac (79295825953591803248640) (79342056620151634273129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (70270403678999028555213860858052282667990791648317984082566832143659457152646645175906980845892525877722386153726524691989795478427477901098945020067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (79342056620151634273129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (70229458841671942909703356348131257701701960576157689320959827437078566606901623464221205758730814570523332730059897859977484655774968007403210014720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (79295825953591803248640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (66381339050327080261640904555315674709066899521720149158751936609190518996859089776648462776819631750015297234266760488378368163 : Int) * 79342056620151634273129 * (70229458841671942909703356348131257701701960576157689320959827437078566606901623464221205758730814570523332730059897859977484655774968007403210014720 : Int) = (66381339050327080261640904555315674709066899521720149158751936609190518996859089776648462776819631750015297234266760488378368163 : Int) * 70270403678999028555213860858052282667990791648317984082566832143659457152646645175906980845892525877722386153726524691989795478427477901098945020067 * (79295825953591803248640 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogP6) / ((1 : Rat) - (q11EdgeS004G012082P05LogY ^ 2))) = N3.frac (66381339050327080261640904555315674709066899521720149158751936609190518996859089776648462776819631750015297234266760488378368163) (70229458841671942909703356348131257701701960576157689320959827437078566606901623464221205758730814570523332730059897859977484655774968007403210014720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70229458841671942909703356348131257701701960576157689320959827437078566606901623464221205758730814570523332730059897859977484655774968007403210014720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35114729420835971454851678174065628850850980288078844660479913718539283303450811732110602879365407285261666365029948929988742327887484003701605007360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (66381339050327080261640904555315674709066899521720149158751936609190518996859089776648462776819631750015297234266760488378368163 : Int) * (35114729420835971454851678174065628850850980288078844660479913718539283303450811732110602879365407285261666365029948929988742327887484003701605007360 : Int) = (66381339050327080261640904555315674709066899521720149158751936609190518996859089776648462776819631750015297234266760488378368163 : Int) * 1 * 70229458841671942909703356348131257701701960576157689320959827437078566606901623464221205758730814570523332730059897859977484655774968007403210014720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogP6) / ((1 : Rat) - (q11EdgeS004G012082P05LogY ^ 2)))) = N3.frac (66381339050327080261640904555315674709066899521720149158751936609190518996859089776648462776819631750015297234266760488378368163) (35114729420835971454851678174065628850850980288078844660479913718539283303450811732110602879365407285261666365029948929988742327887484003701605007360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G012082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G012082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G012082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G012082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1153906137241 : Int) * 137438953472 - (144238267155 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G012082P05LogUp - q11EdgeS004G012082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1153906137240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (144238267155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1153906137240 : Int) = (1 : Int) * 1099511627776 * (144238267155 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G012082P05LogUp - q11EdgeS004G012082P05LogDown) / q11EdgeS004G012082P05LogDown) = N3.frac (1) (1153906137240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35114729420835971454851678174065628850850980288078844660479913718539283303450811732110602879365407285261666365029948929988742327887484003701605007360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((148183535522307442234186313307975147529092179517245124198536429027516190947009664984557639987929529775955777930056187650100943432 : Int) * 35114729420835971454851678174065628850850980288078844660479913718539283303450811732110602879365407285261666365029948929988742327887484003701605007360 - (66381339050327080261640904555315674709066899521720149158751936609190518996859089776648462776819631750015297234266760488378368163 : Int) * 3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195) * (8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160 : Int) = (391677861398825979520522635684273297299530151988422110849983447040481147552843686582508987812079959618977829001063075204183070999352167548617479318763 : Int) * 3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195 * 35114729420835971454851678174065628850850980288078844660479913718539283303450811732110602879365407285261666365029948929988742327887484003701605007360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogP6) / ((1 : Rat) - (q11EdgeS004G012082P05LogY ^ 2))))) = N3.frac (391677861398825979520522635684273297299530151988422110849983447040481147552843686582508987812079959618977829001063075204183070999352167548617479318763) (8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G012082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (773573159810362759215425268002429987387330670027371703774534232042558140096391440402750898850766094483894818336669750483264873289299850926882816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((391677861398825979520522635684273297299530151988422110849983447040481147552843686582508987812079959618977829001063075204183070999352167548617479318763 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160) * (773573159810362759215425268002429987387330670027371703774534232042558140096391440402750898850766094483894818336669750483264873289299850926882816000000000000000000000 : Int) = (573553366351499673695444749941416633706417639637148360810227397783112737966342223044774327501310623218651717758648422570577005312810049341086712623563382744855825147 : Int) * 8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogP6) / ((1 : Rat) - (q11EdgeS004G012082P05LogY ^ 2))))) + ((q11EdgeS004G012082P05LogK : Rat) * L2.lo)) = N3.frac (573553366351499673695444749941416633706417639637148360810227397783112737966342223044774327501310623218651717758648422570577005312810049341086712623563382744855825147) (773573159810362759215425268002429987387330670027371703774534232042558140096391440402750898850766094483894818336669750483264873289299850926882816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35114729420835971454851678174065628850850980288078844660479913718539283303450811732110602879365407285261666365029948929988742327887484003701605007360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((148183535522307442234186313307975147529092179517245124198536429027516190947009664984557639987929529775955777930056187650100943432 : Int) * 35114729420835971454851678174065628850850980288078844660479913718539283303450811732110602879365407285261666365029948929988742327887484003701605007360 + (66381339050327080261640904555315674709066899521720149158751936609190518996859089776648462776819631750015297234266760488378368163 : Int) * 3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195) * (8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160 : Int) = (391677861398825979551190814325524408380408249892977952565572354619515856464187081295955007588628859095789418803953745072690138321583410894248285410069 : Int) * 3068825779415072273146666090267343047180779421005843664831512541142923087610415041006351102583060259828633088006471282233106568195 * 35114729420835971454851678174065628850850980288078844660479913718539283303450811732110602879365407285261666365029948929988742327887484003701605007360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogP6) / ((1 : Rat) - (q11EdgeS004G012082P05LogY ^ 2))))) = N3.frac (391677861398825979551190814325524408380408249892977952565572354619515856464187081295955007588628859095789418803953745072690138321583410894248285410069) (8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1153906137240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((391677861398825979551190814325524408380408249892977952565572354619515856464187081295955007588628859095789418803953745072690138321583410894248285410069 : Int) * 1153906137240 + (1 : Int) * 8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160) * (8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160 : Int) = (391677861405855582943035851884266440310611141778020316625844308734363926711879192828291047796686873449862904105053073967288156451479079458984455410453 : Int) * 8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160 * 1153906137240 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogP6) / ((1 : Rat) - (q11EdgeS004G012082P05LogY ^ 2))))) + ((q11EdgeS004G012082P05LogUp - q11EdgeS004G012082P05LogDown) / q11EdgeS004G012082P05LogDown)) = N3.frac (391677861405855582943035851884266440310611141778020316625844308734363926711879192828291047796686873449862904105053073967288156451479079458984455410453) (8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G012082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (773573159810362759215425268002429987387330670027371703774534232042558140096391440402750898850766094483894818336669750483264873289299850926882816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((391677861405855582943035851884266440310611141778020316625844308734363926711879192828291047796686873449862904105053073967288156451479079458984455410453 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160) * (773573159810362759215425268002429987387330670027371703774534232042558140096391440402750898850766094483894818336669750483264873289299850926882816000000000000000000000 : Int) = (573553366352170068920075555786315453860336070675795761288629291221492883256297969344018696476731007753583150899319523935285002671365731534193781216534422402911614213 : Int) * 8111502496213109406070737658209160264546576446546213116570860068982574443097137510117549265133409082895444930321918202827399477742008804855070756700160 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogP6) / ((1 : Rat) - (q11EdgeS004G012082P05LogY ^ 2))))) + ((q11EdgeS004G012082P05LogUp - q11EdgeS004G012082P05LogDown) / q11EdgeS004G012082P05LogDown)) + ((q11EdgeS004G012082P05LogK : Rat) * L2.hi)) = N3.frac (573553366352170068920075555786315453860336070675795761288629291221492883256297969344018696476731007753583150899319523935285002671365731534193781216534422402911614213) (773573159810362759215425268002429987387330670027371703774534232042558140096391440402750898850766094483894818336669750483264873289299850926882816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (773573159810362759215425268002429987387330670027371703774534232042558140096391440402750898850766094483894818336669750483264873289299850926882816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (815215196463 : Int) * 773573159810362759215425268002429987387330670027371703774534232042558140096391440402750898850766094483894818336669750483264873289299850926882816000000000000000000000 ≤ (573553366351499673695444749941416633706417639637148360810227397783112737966342223044774327501310623218651717758648422570577005312810049341086712623563382744855825147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233299826509632689664893836580222811611523113179329734330076369713467715358149909264643475793235637074127884905858482839798406633740139880222687305339197813604483072 rfl
  have hInt114 : (573553366351499673695444749941416633706417639637148360810227397783112737966342223044774327501310623218651717758648422570577005312810049341086712623563382744855825147 : Int) * 1099511627776 < ((815215196463 : Int)+1) * 773573159810362759215425268002429987387330670027371703774534232042558140096391440402750898850766094483894818336669750483264873289299850926882816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540273333300730069550531431422207175775807556848041969444457862329090424738241531138107423057530457409766933430811267643466466655559711046660128694660802186395516927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogP6) / ((1 : Rat) - (q11EdgeS004G012082P05LogY ^ 2))))) + ((q11EdgeS004G012082P05LogK : Rat) * L2.lo))) = N3.frac (815215196463) 1099511627776 := root129_rdn_cert (815215196463 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (773573159810362759215425268002429987387330670027371703774534232042558140096391440402750898850766094483894818336669750483264873289299850926882816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((815215196465 : Int)-1) * 773573159810362759215425268002429987387330670027371703774534232042558140096391440402750898850766094483894818336669750483264873289299850926882816000000000000000000000 < (573553366352170068920075555786315453860336070675795761288629291221492883256297969344018696476731007753583150899319523935285002671365731534193781216534422402911614213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196834011386344433608785302034521800255398108470585016109389238109531691748822599828312910836786327638027717121973946987199981821730844662613677761310265191367180287 rfl
  have hInt118 : (573553366352170068920075555786315453860336070675795761288629291221492883256297969344018696476731007753583150899319523935285002671365731534193781216534422402911614213 : Int) * 1099511627776 ≤ (815215196465 : Int) * 773573159810362759215425268002429987387330670027371703774534232042558140096391440402750898850766094483894818336669750483264873289299850926882816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576739148424018325606639965967908187131932561556786687665144993933026448347568840574437988013979766845867101214695803496064891467569006264269138238689734808632819712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogP6) / ((1 : Rat) - (q11EdgeS004G012082P05LogY ^ 2))))) + ((q11EdgeS004G012082P05LogUp - q11EdgeS004G012082P05LogDown) / q11EdgeS004G012082P05LogDown)) + ((q11EdgeS004G012082P05LogK : Rat) * L2.hi))) = N3.frac (815215196465) 1099511627776 := root129_rup_cert (815215196465 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G012082P05LogPositive.lo = N3.frac (815215196463) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G012082P05LogPositive.hi = N3.frac (815215196465) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (815215196463 : Int) * 1099511627776 = (815215196463 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogP6) / ((1 : Rat) - (q11EdgeS004G012082P05LogY ^ 2))))) + ((q11EdgeS004G012082P05LogK : Rat) * L2.lo))) = q11EdgeS004G012082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (815215196465 : Int) * 1099511627776 = (815215196465 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P05LogY * q11EdgeS004G012082P05LogP6) / ((1 : Rat) - (q11EdgeS004G012082P05LogY ^ 2))))) + ((q11EdgeS004G012082P05LogUp - q11EdgeS004G012082P05LogDown) / q11EdgeS004G012082P05LogDown)) + ((q11EdgeS004G012082P05LogK : Rat) * L2.hi))) = q11EdgeS004G012082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G012082P05LogValue : QI := ⟨((815215196463 : Rat) / 1099511627776), ((815215196465 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082P05LogValue_exact : logI q11EdgeS004G012082P05LogArgument = q11EdgeS004G012082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082P05LogArgument q11EdgeS004G012082P05LogK q11EdgeS004G012082P05LogPositive q11EdgeS004G012082P05LogValue q11EdgeS004G012082P05LogK_exact q11EdgeS004G012082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P05LogArgument = N3.frac (16203878201155691581187504688226647009401129) (7720018085633314686361760772720429006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7720018085633314686361760772720429006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7720018085633314686361760772720429006249999 rfl
  have hInt7 : (0 : Int) * 7720018085633314686361760772720429006250000 < (16203878201155691581187504688226647009401129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16203878201155691581187504688226647009401128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P05LogPositive.lo = N3.frac (815215196463) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G012082P05LogPositive.hi = N3.frac (815215196465) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G012082P05LogValue.lo = N3.frac (815215196463) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G012082P05LogValue.hi = N3.frac (815215196465) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (815215196463 : Int) * 1099511627776 = (815215196463 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G012082P05LogPositive.lo = q11EdgeS004G012082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (815215196465 : Int) * 1099511627776 = (815215196465 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G012082P05LogPositive.hi = q11EdgeS004G012082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082P05AtanMagnitude : Rat := ((272537688292984326721 : Rat) / 146983483975000000000)
def q11EdgeS004G012082P05AtanReduced : Rat := ((146983483975000000000 : Rat) / 272537688292984326721)
def q11EdgeS004G012082P05AtanRatio : Rat := ((21429279657015673279 : Rat) / 692058860560968653442)
def q11EdgeS004G012082P05AtanDown : Rat := ((34045864449 : Rat) / 1099511627776)
def q11EdgeS004G012082P05AtanUp : Rat := ((17022932225 : Rat) / 549755813888)
def q11EdgeS004G012082P05AtanIndex : Nat := 2
theorem q11EdgeS004G012082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082P05AtanArgument = q11EdgeS004G012082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082P05AtanArgument = N3.frac (272537688292984326721) (146983483975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (146983483975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146983483974999999999 rfl
  have hInt5 : (0 : Int) * 146983483975000000000 ≤ (272537688292984326721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272537688292984326721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082P05AtanMagnitude = N3.frac (272537688292984326721) (146983483975000000000) := rfl
  have hInt8 : (146983483975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (146983483975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (272537688292984326721 : Int) * 146983483975000000000 = (272537688292984326721 : Int) * 146983483975000000000 := rfl
  have hBridge11 : q11EdgeS004G012082P05AtanArgument = q11EdgeS004G012082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082P05AtanMagnitude = q11EdgeS004G012082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G012082P05AtanMagnitude = N3.frac (272537688292984326721) (146983483975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (146983483975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146983483974999999999 rfl
  have hInt5 : (1 : Int) * 146983483975000000000 < (272537688292984326721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125554204317984326720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (146983483975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (272537688292984326721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (272537688292984326721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 146983483975000000000 * (272537688292984326721 : Int) = (146983483975000000000 : Int) * 1 * (272537688292984326721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082P05AtanMagnitude) = N3.frac (146983483975000000000) (272537688292984326721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082P05AtanReduced = N3.frac (146983483975000000000) (272537688292984326721) := rfl
  have hInt14 : (272537688292984326721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (272537688292984326721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (146983483975000000000 : Int) * 272537688292984326721 = (146983483975000000000 : Int) * 272537688292984326721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082P05AtanMagnitude) = q11EdgeS004G012082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082P05AtanIndex_exact : atIdx q11EdgeS004G012082P05AtanReduced = q11EdgeS004G012082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G012082P05AtanReduced = N3.frac (146983483975000000000) (272537688292984326721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (272537688292984326721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272537688292984326720 rfl
  have hInt12 : (1 : Int) * 272537688292984326721 ≤ (146983483975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 903330183507015673279 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (272537688292984326721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272537688292984326720 rfl
  have hInt24 : (3 : Int) * 272537688292984326721 ≤ (146983483975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358254806921047019837 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (272537688292984326721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272537688292984326720 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (146983483975000000000 : Int) * 8 < (5 : Int) * 272537688292984326721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186820569664921633604 rfl
  have hBridge37 : q11EdgeS004G012082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G012082P05AtanIndex]
theorem q11EdgeS004G012082P05AtanRatio_exact : (q11EdgeS004G012082P05AtanReduced - (q11EdgeS004G012082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082P05AtanReduced * ((q11EdgeS004G012082P05AtanIndex : Rat) / 4)) = q11EdgeS004G012082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G012082P05AtanReduced = N3.frac (146983483975000000000) (272537688292984326721) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G012082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G012082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G012082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (272537688292984326721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (545075376585968653442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((146983483975000000000 : Int) * 2 - (1 : Int) * 272537688292984326721) * (545075376585968653442 : Int) = (21429279657015673279 : Int) * 272537688292984326721 * 2 := rfl
  have hBridge16 : (q11EdgeS004G012082P05AtanReduced - ((q11EdgeS004G012082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (21429279657015673279) (545075376585968653442) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (272537688292984326721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272537688292984326721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146983483975000000000 : Int) * (1 : Int) * (272537688292984326721 : Int) = (73491741987500000000 : Int) * 272537688292984326721 * 2 := rfl
  have hBridge22 : (q11EdgeS004G012082P05AtanReduced * ((q11EdgeS004G012082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (73491741987500000000) (272537688292984326721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (272537688292984326721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272537688292984326721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 272537688292984326721 + (73491741987500000000 : Int) * 1) * (272537688292984326721 : Int) = (346029430280484326721 : Int) * 1 * 272537688292984326721 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082P05AtanReduced * ((q11EdgeS004G012082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (346029430280484326721) (272537688292984326721) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (545075376585968653442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (272537688292984326721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (692058860560968653442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346029430280484326721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21429279657015673279 : Int) * 272537688292984326721 * (692058860560968653442 : Int) = (21429279657015673279 : Int) * 545075376585968653442 * (346029430280484326721 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082P05AtanReduced - ((q11EdgeS004G012082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P05AtanReduced * ((q11EdgeS004G012082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21429279657015673279) (692058860560968653442) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082P05AtanRatio = N3.frac (21429279657015673279) (692058860560968653442) := rfl
  have hInt35 : (692058860560968653442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (692058860560968653442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21429279657015673279 : Int) * 692058860560968653442 = (21429279657015673279 : Int) * 692058860560968653442 := rfl
  have hBridge38 : ((q11EdgeS004G012082P05AtanReduced - ((q11EdgeS004G012082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P05AtanReduced * ((q11EdgeS004G012082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082P05AtanDown_exact : rdn q11EdgeS004G012082P05AtanRatio = q11EdgeS004G012082P05AtanDown := by
  have hBridge1 : q11EdgeS004G012082P05AtanRatio = N3.frac (21429279657015673279) (692058860560968653442) := rfl
  have hInt2 : 0 < (692058860560968653442 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34045864449 : Int) * 692058860560968653442 ≤ (21429279657015673279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364295030113488114046 rfl
  have hInt4 : (21429279657015673279 : Int) * 1099511627776 < ((34045864449 : Int)+1) * 692058860560968653442 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327763830447480539395 rfl
  have hBridge5 : (rdn q11EdgeS004G012082P05AtanRatio) = N3.frac (34045864449) 1099511627776 := root129_rdn_cert (34045864449 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34045864449 : Int) * 1099511627776 = (34045864449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082P05AtanRatio) = q11EdgeS004G012082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082P05AtanUp_exact : rup q11EdgeS004G012082P05AtanRatio = q11EdgeS004G012082P05AtanUp := by
  have hBridge1 : q11EdgeS004G012082P05AtanRatio = N3.frac (21429279657015673279) (692058860560968653442) := rfl
  have hInt2 : 0 < (692058860560968653442 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34045864450 : Int)-1) * 692058860560968653442 < (21429279657015673279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364295030113488114045 rfl
  have hInt4 : (21429279657015673279 : Int) * 1099511627776 ≤ (34045864450 : Int) * 692058860560968653442 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327763830447480539396 rfl
  have hBridge5 : (rup q11EdgeS004G012082P05AtanRatio) = N3.frac (34045864450) 1099511627776 := root129_rup_cert (34045864450 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P05AtanUp = N3.frac (17022932225) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34045864450 : Int) * 549755813888 = (17022932225 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082P05AtanRatio) = q11EdgeS004G012082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082P05AtanH0 : Rat := ((993848649437309147761406947266002228940709659189594345563589977588361190368527792273836374224284362608306507081525467517917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G012082P05AtanH1 : Rat := ((821882247048465734112508049339341009751290806441633401727856676492751289790777112194287545571201129 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G012082P05AtanH2 : Rat := ((135954120276904489298888941449681321731752261063488238683463026276502899677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G012082P05AtanH3 : Rat := ((16064538591137732340549059755267777321915330500615 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G012082P05AtanH4 : Rat := ((13287751927786203783105527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G012082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P05AtanP1 : Rat := ((1159120886079682073601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G012082P05AtanP2 : Rat := ((1343561228546147307507765893825355181107201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G012082P05AtanP3 : Rat := ((1557349881734716503665380146713249408620538787081036674753100801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G012082P05AtanP4 : Rat := ((1805156774852432678586332009187005849585264274298308079750774463971486562528254054401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G012082P05AtanP5 : Rat := ((2092394920379692920653477712588016043847115466448272452931349992905278771669771554611138147490807139968001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G012082P05AtanP6 : Rat := ((2425338654139135480643840011365563573837334746610219536600256392606237082229826554704073445669323949737576618766712564466841601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G012082P05AtanH6_exact : hsum (-q11EdgeS004G012082P05AtanDown ^ 2) 6 0 = q11EdgeS004G012082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34045864449 : Int) * (34045864449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05AtanDown ^ 2) = (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) := pow_two q11EdgeS004G012082P05AtanDown
  have hBridge8 : (q11EdgeS004G012082P05AtanDown ^ 2) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P05AtanDown ^ 2)) = N3.frac (-1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082P05AtanH5_exact : hsum (-q11EdgeS004G012082P05AtanDown ^ 2) 5 1 = q11EdgeS004G012082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34045864449 : Int) * (34045864449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05AtanDown ^ 2) = (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) := pow_two q11EdgeS004G012082P05AtanDown
  have hBridge8 : (q11EdgeS004G012082P05AtanDown ^ 2) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P05AtanDown ^ 2)) = N3.frac (-1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1159120886079682073601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH6)) = q11EdgeS004G012082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P05AtanDown ^ 2) 5 0 q11EdgeS004G012082P05AtanH6 q11EdgeS004G012082P05AtanH5 q11EdgeS004G012082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_75b236f618fddeed : q11EdgeS004G012082P05AtanH4 = N3.frac (13287751927786203783105527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanH4_exact : hsum (-q11EdgeS004G012082P05AtanDown ^ 2) 4 2 = q11EdgeS004G012082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34045864449 : Int) * (34045864449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05AtanDown ^ 2) = (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) := pow_two q11EdgeS004G012082P05AtanDown
  have hBridge8 : (q11EdgeS004G012082P05AtanDown ^ 2) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P05AtanDown ^ 2)) = N3.frac (-1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P05AtanH4 = N3.frac (13287751927786203783105527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_75b236f618fddeed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1159120886079682073601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1159120886079682073601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH5) = N3.frac (-1159120886079682073601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1159120886079682073601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287751927786203783105527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH5)) = N3.frac (13287751927786203783105527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287751927786203783105527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287751927786203783105527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH5)) = q11EdgeS004G012082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P05AtanDown ^ 2) 4 1 q11EdgeS004G012082P05AtanH5 q11EdgeS004G012082P05AtanH4 q11EdgeS004G012082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2190ef80438c6a0e : q11EdgeS004G012082P05AtanH3 = N3.frac (16064538591137732340549059755267777321915330500615) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanH3_exact : hsum (-q11EdgeS004G012082P05AtanDown ^ 2) 3 3 = q11EdgeS004G012082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34045864449 : Int) * (34045864449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05AtanDown ^ 2) = (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) := pow_two q11EdgeS004G012082P05AtanDown
  have hBridge8 : (q11EdgeS004G012082P05AtanDown ^ 2) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P05AtanDown ^ 2)) = N3.frac (-1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P05AtanH3 = N3.frac (16064538591137732340549059755267777321915330500615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2190ef80438c6a0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P05AtanH4 = N3.frac (13287751927786203783105527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_75b236f618fddeed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1159120886079682073601 : Int) * (13287751927786203783105527 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1711345643171394241639057801619413471418210303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH4) = N3.frac (-1711345643171394241639057801619413471418210303) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1711345643171394241639057801619413471418210303 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16064538591137732340549059755267777321915330500615 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH4)) = N3.frac (16064538591137732340549059755267777321915330500615) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16064538591137732340549059755267777321915330500615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16064538591137732340549059755267777321915330500615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH4)) = q11EdgeS004G012082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P05AtanDown ^ 2) 3 2 q11EdgeS004G012082P05AtanH4 q11EdgeS004G012082P05AtanH3 q11EdgeS004G012082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_79f8282dc7ef42a6 : q11EdgeS004G012082P05AtanH2 = N3.frac (135954120276904489298888941449681321731752261063488238683463026276502899677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanH2_exact : hsum (-q11EdgeS004G012082P05AtanDown ^ 2) 2 4 = q11EdgeS004G012082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34045864449 : Int) * (34045864449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05AtanDown ^ 2) = (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) := pow_two q11EdgeS004G012082P05AtanDown
  have hBridge8 : (q11EdgeS004G012082P05AtanDown ^ 2) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P05AtanDown ^ 2)) = N3.frac (-1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P05AtanH2 = N3.frac (135954120276904489298888941449681321731752261063488238683463026276502899677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79f8282dc7ef42a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P05AtanH3 = N3.frac (16064538591137732340549059755267777321915330500615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2190ef80438c6a0e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1159120886079682073601 : Int) * (16064538591137732340549059755267777321915330500615 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-18620742206220815804993221504680797392799799186884218380130244605764615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH3) = N3.frac (-18620742206220815804993221504680797392799799186884218380130244605764615) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-18620742206220815804993221504680797392799799186884218380130244605764615 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135954120276904489298888941449681321731752261063488238683463026276502899677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH3)) = N3.frac (135954120276904489298888941449681321731752261063488238683463026276502899677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135954120276904489298888941449681321731752261063488238683463026276502899677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135954120276904489298888941449681321731752261063488238683463026276502899677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH3)) = q11EdgeS004G012082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P05AtanDown ^ 2) 2 3 q11EdgeS004G012082P05AtanH3 q11EdgeS004G012082P05AtanH2 q11EdgeS004G012082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_006353f4f90853a9 : q11EdgeS004G012082P05AtanH1 = N3.frac (821882247048465734112508049339341009751290806441633401727856676492751289790777112194287545571201129) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanH1_exact : hsum (-q11EdgeS004G012082P05AtanDown ^ 2) 1 5 = q11EdgeS004G012082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34045864449 : Int) * (34045864449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05AtanDown ^ 2) = (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) := pow_two q11EdgeS004G012082P05AtanDown
  have hBridge8 : (q11EdgeS004G012082P05AtanDown ^ 2) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P05AtanDown ^ 2)) = N3.frac (-1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P05AtanH1 = N3.frac (821882247048465734112508049339341009751290806441633401727856676492751289790777112194287545571201129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_006353f4f90853a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P05AtanH2 = N3.frac (135954120276904489298888941449681321731752261063488238683463026276502899677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79f8282dc7ef42a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1159120886079682073601 : Int) * (135954120276904489298888941449681321731752261063488238683463026276502899677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-157587260361549203191769178645518123583478221892638233918114172934434878256499854850952633126877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH2) = N3.frac (-157587260361549203191769178645518123583478221892638233918114172934434878256499854850952633126877) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-157587260361549203191769178645518123583478221892638233918114172934434878256499854850952633126877 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821882247048465734112508049339341009751290806441633401727856676492751289790777112194287545571201129 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH2)) = N3.frac (821882247048465734112508049339341009751290806441633401727856676492751289790777112194287545571201129) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821882247048465734112508049339341009751290806441633401727856676492751289790777112194287545571201129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821882247048465734112508049339341009751290806441633401727856676492751289790777112194287545571201129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH2)) = q11EdgeS004G012082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P05AtanDown ^ 2) 1 4 q11EdgeS004G012082P05AtanH2 q11EdgeS004G012082P05AtanH1 q11EdgeS004G012082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_974b127ac849319b : q11EdgeS004G012082P05AtanH0 = N3.frac (993848649437309147761406947266002228940709659189594345563589977588361190368527792273836374224284362608306507081525467517917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanH0_exact : hsum (-q11EdgeS004G012082P05AtanDown ^ 2) 0 6 = q11EdgeS004G012082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34045864449 : Int) * (34045864449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P05AtanDown ^ 2) = (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) := pow_two q11EdgeS004G012082P05AtanDown
  have hBridge8 : (q11EdgeS004G012082P05AtanDown ^ 2) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P05AtanDown ^ 2)) = N3.frac (-1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P05AtanH0 = N3.frac (993848649437309147761406947266002228940709659189594345563589977588361190368527792273836374224284362608306507081525467517917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_974b127ac849319b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P05AtanH1 = N3.frac (821882247048465734112508049339341009751290806441633401727856676492751289790777112194287545571201129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_006353f4f90853a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1159120886079682073601 : Int) * (821882247048465734112508049339341009751290806441633401727856676492751289790777112194287545571201129 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-317553626150659256121933955157342676227071049656706876213874679788144107956067658577086788568702494516214127982317431843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH1) = N3.frac (-317553626150659256121933955157342676227071049656706876213874679788144107956067658577086788568702494516214127982317431843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-317553626150659256121933955157342676227071049656706876213874679788144107956067658577086788568702494516214127982317431843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993848649437309147761406947266002228940709659189594345563589977588361190368527792273836374224284362608306507081525467517917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH1)) = N3.frac (993848649437309147761406947266002228940709659189594345563589977588361190368527792273836374224284362608306507081525467517917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993848649437309147761406947266002228940709659189594345563589977588361190368527792273836374224284362608306507081525467517917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993848649437309147761406947266002228940709659189594345563589977588361190368527792273836374224284362608306507081525467517917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P05AtanDown ^ 2)) * q11EdgeS004G012082P05AtanH1)) = q11EdgeS004G012082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P05AtanDown ^ 2) 0 5 q11EdgeS004G012082P05AtanH1 q11EdgeS004G012082P05AtanH0 q11EdgeS004G012082P05AtanH1_exact hBridge33
theorem q11EdgeS004G012082P05AtanP0_exact : (q11EdgeS004G012082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G012082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fb0b5af873e4abe2 : q11EdgeS004G012082P05AtanP1 = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanP1_exact : (q11EdgeS004G012082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G012082P05AtanP1 = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb0b5af873e4abe2
  have hBridge2 : q11EdgeS004G012082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34045864449 : Int) * (34045864449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P05AtanDown ^ 2) = (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) := pow_two q11EdgeS004G012082P05AtanDown
  have hBridge10 : (q11EdgeS004G012082P05AtanDown ^ 2) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1159120886079682073601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P05AtanP0 * (q11EdgeS004G012082P05AtanDown ^ 2)) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1159120886079682073601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1159120886079682073601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P05AtanP0 * (q11EdgeS004G012082P05AtanDown ^ 2)) = q11EdgeS004G012082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P05AtanDown ^ 2) 0 q11EdgeS004G012082P05AtanP0 q11EdgeS004G012082P05AtanP1 q11EdgeS004G012082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5cc6459c07739903 : q11EdgeS004G012082P05AtanP2 = N3.frac (1343561228546147307507765893825355181107201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanP2_exact : (q11EdgeS004G012082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G012082P05AtanP2 = N3.frac (1343561228546147307507765893825355181107201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5cc6459c07739903
  have hBridge2 : q11EdgeS004G012082P05AtanP1 = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb0b5af873e4abe2
  have hBridge3 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34045864449 : Int) * (34045864449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P05AtanDown ^ 2) = (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) := pow_two q11EdgeS004G012082P05AtanDown
  have hBridge10 : (q11EdgeS004G012082P05AtanDown ^ 2) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1159120886079682073601 : Int) * (1159120886079682073601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1343561228546147307507765893825355181107201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P05AtanP1 * (q11EdgeS004G012082P05AtanDown ^ 2)) = N3.frac (1343561228546147307507765893825355181107201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1343561228546147307507765893825355181107201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1343561228546147307507765893825355181107201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P05AtanP1 * (q11EdgeS004G012082P05AtanDown ^ 2)) = q11EdgeS004G012082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P05AtanDown ^ 2) 1 q11EdgeS004G012082P05AtanP1 q11EdgeS004G012082P05AtanP2 q11EdgeS004G012082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8b8267b6069bb041 : q11EdgeS004G012082P05AtanP3 = N3.frac (1557349881734716503665380146713249408620538787081036674753100801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanP3_exact : (q11EdgeS004G012082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G012082P05AtanP3 = N3.frac (1557349881734716503665380146713249408620538787081036674753100801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b8267b6069bb041
  have hBridge2 : q11EdgeS004G012082P05AtanP2 = N3.frac (1343561228546147307507765893825355181107201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5cc6459c07739903
  have hBridge3 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34045864449 : Int) * (34045864449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P05AtanDown ^ 2) = (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) := pow_two q11EdgeS004G012082P05AtanDown
  have hBridge10 : (q11EdgeS004G012082P05AtanDown ^ 2) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1343561228546147307507765893825355181107201 : Int) * (1159120886079682073601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1557349881734716503665380146713249408620538787081036674753100801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P05AtanP2 * (q11EdgeS004G012082P05AtanDown ^ 2)) = N3.frac (1557349881734716503665380146713249408620538787081036674753100801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1557349881734716503665380146713249408620538787081036674753100801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1557349881734716503665380146713249408620538787081036674753100801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P05AtanP2 * (q11EdgeS004G012082P05AtanDown ^ 2)) = q11EdgeS004G012082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P05AtanDown ^ 2) 2 q11EdgeS004G012082P05AtanP2 q11EdgeS004G012082P05AtanP3 q11EdgeS004G012082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_673d7227363362d1 : q11EdgeS004G012082P05AtanP4 = N3.frac (1805156774852432678586332009187005849585264274298308079750774463971486562528254054401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanP4_exact : (q11EdgeS004G012082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G012082P05AtanP4 = N3.frac (1805156774852432678586332009187005849585264274298308079750774463971486562528254054401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_673d7227363362d1
  have hBridge2 : q11EdgeS004G012082P05AtanP3 = N3.frac (1557349881734716503665380146713249408620538787081036674753100801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b8267b6069bb041
  have hBridge3 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34045864449 : Int) * (34045864449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P05AtanDown ^ 2) = (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) := pow_two q11EdgeS004G012082P05AtanDown
  have hBridge10 : (q11EdgeS004G012082P05AtanDown ^ 2) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1557349881734716503665380146713249408620538787081036674753100801 : Int) * (1159120886079682073601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1805156774852432678586332009187005849585264274298308079750774463971486562528254054401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P05AtanP3 * (q11EdgeS004G012082P05AtanDown ^ 2)) = N3.frac (1805156774852432678586332009187005849585264274298308079750774463971486562528254054401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1805156774852432678586332009187005849585264274298308079750774463971486562528254054401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1805156774852432678586332009187005849585264274298308079750774463971486562528254054401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P05AtanP3 * (q11EdgeS004G012082P05AtanDown ^ 2)) = q11EdgeS004G012082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P05AtanDown ^ 2) 3 q11EdgeS004G012082P05AtanP3 q11EdgeS004G012082P05AtanP4 q11EdgeS004G012082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf5232c17ca0ca37 : q11EdgeS004G012082P05AtanP5 = N3.frac (2092394920379692920653477712588016043847115466448272452931349992905278771669771554611138147490807139968001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanP5_exact : (q11EdgeS004G012082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G012082P05AtanP5 = N3.frac (2092394920379692920653477712588016043847115466448272452931349992905278771669771554611138147490807139968001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf5232c17ca0ca37
  have hBridge2 : q11EdgeS004G012082P05AtanP4 = N3.frac (1805156774852432678586332009187005849585264274298308079750774463971486562528254054401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_673d7227363362d1
  have hBridge3 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34045864449 : Int) * (34045864449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P05AtanDown ^ 2) = (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) := pow_two q11EdgeS004G012082P05AtanDown
  have hBridge10 : (q11EdgeS004G012082P05AtanDown ^ 2) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1805156774852432678586332009187005849585264274298308079750774463971486562528254054401 : Int) * (1159120886079682073601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2092394920379692920653477712588016043847115466448272452931349992905278771669771554611138147490807139968001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P05AtanP4 * (q11EdgeS004G012082P05AtanDown ^ 2)) = N3.frac (2092394920379692920653477712588016043847115466448272452931349992905278771669771554611138147490807139968001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2092394920379692920653477712588016043847115466448272452931349992905278771669771554611138147490807139968001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2092394920379692920653477712588016043847115466448272452931349992905278771669771554611138147490807139968001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P05AtanP4 * (q11EdgeS004G012082P05AtanDown ^ 2)) = q11EdgeS004G012082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P05AtanDown ^ 2) 4 q11EdgeS004G012082P05AtanP4 q11EdgeS004G012082P05AtanP5 q11EdgeS004G012082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7065bf57cccadc6d : q11EdgeS004G012082P05AtanP6 = N3.frac (2425338654139135480643840011365563573837334746610219536600256392606237082229826554704073445669323949737576618766712564466841601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanP6_exact : (q11EdgeS004G012082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G012082P05AtanP6 = N3.frac (2425338654139135480643840011365563573837334746610219536600256392606237082229826554704073445669323949737576618766712564466841601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7065bf57cccadc6d
  have hBridge2 : q11EdgeS004G012082P05AtanP5 = N3.frac (2092394920379692920653477712588016043847115466448272452931349992905278771669771554611138147490807139968001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf5232c17ca0ca37
  have hBridge3 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34045864449 : Int) * (34045864449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1159120886079682073601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P05AtanDown ^ 2) = (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanDown) := pow_two q11EdgeS004G012082P05AtanDown
  have hBridge10 : (q11EdgeS004G012082P05AtanDown ^ 2) = N3.frac (1159120886079682073601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2092394920379692920653477712588016043847115466448272452931349992905278771669771554611138147490807139968001 : Int) * (1159120886079682073601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2425338654139135480643840011365563573837334746610219536600256392606237082229826554704073445669323949737576618766712564466841601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P05AtanP5 * (q11EdgeS004G012082P05AtanDown ^ 2)) = N3.frac (2425338654139135480643840011365563573837334746610219536600256392606237082229826554704073445669323949737576618766712564466841601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2425338654139135480643840011365563573837334746610219536600256392606237082229826554704073445669323949737576618766712564466841601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2425338654139135480643840011365563573837334746610219536600256392606237082229826554704073445669323949737576618766712564466841601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P05AtanP5 * (q11EdgeS004G012082P05AtanDown ^ 2)) = q11EdgeS004G012082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P05AtanDown ^ 2) 5 q11EdgeS004G012082P05AtanP5 q11EdgeS004G012082P05AtanP6 q11EdgeS004G012082P05AtanP5_exact hBridge19
def q11EdgeS004G012082P05AtanSeries : QI := ⟨((531774640924792882514260974300614339112263909718177826171330342508087558659758059220533272565073031607293806384589266313643958712946503905785643189391799770239 : Rat) / (5005 * 2 ^ 520)), ((531774640940417234072173533736219879754614620089271399427814107318205197610225465823140808114611698643727970936580790441987412327436320076911593646505892094849 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G012082P05AtanShifted : QI := ⟨((810322695919322177270807721535705126848674365808995330076249912095606638359551380579976326396543696825298814895837162303421346471859646335308781080193569095776847848853462607 : Rat) / (477313995361328125 * 2 ^ 520)), ((162064539184162446310314874453550677916695568755075943605099464510047045230532198635854948456608072962374041964243322318017912971773414653306794214850118681096725589855045309 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G012082P05AtanPositive : QI := ⟨((352632638114959707689084428387902621126180715998966868792406809416011113751350060311002961492278312626218776391264524224431625149553965244628845162452435633202939293081532739 : Rat) / (95462799072265625 * 2 ^ 520)), ((1763163190576288592734380452667821463395415065177529798789703604254906926185541850802973798173390929191260660287747645562096438061806472232069981990825280671837431206121841073 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G012082P05AtanValue : QI := ⟨((1183287899271 : Rat) / 1099511627776), ((1183287899273 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ddd70b97f7d8a6b8 : q11EdgeS004G012082P05AtanSeries.lo = N3.frac (531774640924792882514260974300614339112263909718177826171330342508087558659758059220533272565073031607293806384589266313643958712946503905785643189391799770239) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71b72107a070921c : q11EdgeS004G012082P05AtanSeries.hi = N3.frac (531774640940417234072173533736219879754614620089271399427814107318205197610225465823140808114611698643727970936580790441987412327436320076911593646505892094849) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanSeries_exact : atser q11EdgeS004G012082P05AtanRatio = q11EdgeS004G012082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082P05AtanRatio q11EdgeS004G012082P05AtanDown q11EdgeS004G012082P05AtanUp q11EdgeS004G012082P05AtanH0 q11EdgeS004G012082P05AtanP6 q11EdgeS004G012082P05AtanSeries
    q11EdgeS004G012082P05AtanDown_exact q11EdgeS004G012082P05AtanUp_exact q11EdgeS004G012082P05AtanH0_exact q11EdgeS004G012082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P05AtanDown = N3.frac (34045864449) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082P05AtanUp = N3.frac (17022932225) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G012082P05AtanH0 = N3.frac (993848649437309147761406947266002228940709659189594345563589977588361190368527792273836374224284362608306507081525467517917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_974b127ac849319b
  have hBridge7 : q11EdgeS004G012082P05AtanP6 = N3.frac (2425338654139135480643840011365563573837334746610219536600256392606237082229826554704073445669323949737576618766712564466841601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7065bf57cccadc6d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34045864449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34045864449 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G012082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (34045864449 : Int) * (993848649437309147761406947266002228940709659189594345563589977588361190368527792273836374224284362608306507081525467517917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (33836436401564347367992572720145203032647265914633916280354848886788293007339181571444262686045622933392767421542274659256354660832733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanH0) = N3.frac (33836436401564347367992572720145203032647265914633916280354848886788293007339181571444262686045622933392767421542274659256354660832733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34045864449 : Int) * (2425338654139135480643840011365563573837334746610219536600256392606237082229826554704073445669323949737576618766712564466841601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (82572751061741099360046640273794596821357901558529296581223923441317673533553941546235567839398169270234822684283245523183263102800142849 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanP6) = N3.frac (82572751061741099360046640273794596821357901558529296581223923441317673533553941546235567839398169270234822684283245523183263102800142849) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (82572751061741099360046640273794596821357901558529296581223923441317673533553941546235567839398169270234822684283245523183263102800142849 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (82572751061741099360046640273794596821357901558529296581223923441317673533553941546235567839398169270234822684283245523183263102800142849 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanP6) / (13 : Rat)) = N3.frac (82572751061741099360046640273794596821357901558529296581223923441317673533553941546235567839398169270234822684283245523183263102800142849) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((33836436401564347367992572720145203032647265914633916280354848886788293007339181571444262686045622933392767421542274659256354660832733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (82572751061741099360046640273794596821357901558529296581223923441317673533553941546235567839398169270234822684283245523183263102800142849 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (531774640924792882514260974300614339112263909718177826171330342508087558659758059220533272565073031607293806384589266313643958712946503905785643189391799770239 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanH0) - ((q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanP6) / (13 : Rat))) = N3.frac (531774640924792882514260974300614339112263909718177826171330342508087558659758059220533272565073031607293806384589266313643958712946503905785643189391799770239) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((33836436401564347367992572720145203032647265914633916280354848886788293007339181571444262686045622933392767421542274659256354660832733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (82572751061741099360046640273794596821357901558529296581223923441317673533553941546235567839398169270234822684283245523183263102800142849 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (531774640924792882577841992618154985619499822728999665723775926708155117027300480270347881185909566597895193620925856651724772179844602958636755778547909763969 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanH0) + ((q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanP6) / (13 : Rat))) = N3.frac (531774640924792882577841992618154985619499822728999665723775926708155117027300480270347881185909566597895193620925856651724772179844602958636755778547909763969) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17022932225 : Int) * 1099511627776 - (34045864449 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G012082P05AtanUp - q11EdgeS004G012082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((531774640924792882577841992618154985619499822728999665723775926708155117027300480270347881185909566597895193620925856651724772179844602958636755778547909763969 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (531774640940417234072173533736219879754614620089271399427814107318205197610225465823140808114611698643727970936580790441987412327436320076911593646505892094849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanH0) + ((q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P05AtanUp - q11EdgeS004G012082P05AtanDown)) = N3.frac (531774640940417234072173533736219879754614620089271399427814107318205197610225465823140808114611698643727970936580790441987412327436320076911593646505892094849) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G012082P05AtanSeries.lo = N3.frac (531774640924792882514260974300614339112263909718177826171330342508087558659758059220533272565073031607293806384589266313643958712946503905785643189391799770239) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddd70b97f7d8a6b8
  have hBridge52 : q11EdgeS004G012082P05AtanSeries.hi = N3.frac (531774640940417234072173533736219879754614620089271399427814107318205197610225465823140808114611698643727970936580790441987412327436320076911593646505892094849) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71b72107a070921c
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (531774640924792882514260974300614339112263909718177826171330342508087558659758059220533272565073031607293806384589266313643958712946503905785643189391799770239 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (531774640924792882514260974300614339112263909718177826171330342508087558659758059220533272565073031607293806384589266313643958712946503905785643189391799770239 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanH0) - ((q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanP6) / (13 : Rat))) = q11EdgeS004G012082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (531774640940417234072173533736219879754614620089271399427814107318205197610225465823140808114611698643727970936580790441987412327436320076911593646505892094849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (531774640940417234072173533736219879754614620089271399427814107318205197610225465823140808114611698643727970936580790441987412327436320076911593646505892094849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanH0) + ((q11EdgeS004G012082P05AtanDown * q11EdgeS004G012082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P05AtanUp - q11EdgeS004G012082P05AtanDown)) = q11EdgeS004G012082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5c3eb7d3b14fe025 : q11EdgeS004G012082P05AtanShifted.lo = N3.frac (810322695919322177270807721535705126848674365808995330076249912095606638359551380579976326396543696825298814895837162303421346471859646335308781080193569095776847848853462607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b29d2cf78b0f927 : q11EdgeS004G012082P05AtanShifted.hi = N3.frac (162064539184162446310314874453550677916695568755075943605099464510047045230532198635854948456608072962374041964243322318017912971773414653306794214850118681096725589855045309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanShifted_exact : atanS q11EdgeS004G012082P05AtanReduced = q11EdgeS004G012082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082P05AtanReduced q11EdgeS004G012082P05AtanRatio q11EdgeS004G012082P05AtanIndex q11EdgeS004G012082P05AtanSeries q11EdgeS004G012082P05AtanShifted
    q11EdgeS004G012082P05AtanIndex_exact q11EdgeS004G012082P05AtanRatio_exact q11EdgeS004G012082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082P05AtanSeries.lo = N3.frac (531774640924792882514260974300614339112263909718177826171330342508087558659758059220533272565073031607293806384589266313643958712946503905785643189391799770239) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddd70b97f7d8a6b8
  have hBridge9 : q11EdgeS004G012082P05AtanSeries.hi = N3.frac (531774640940417234072173533736219879754614620089271399427814107318205197610225465823140808114611698643727970936580790441987412327436320076911593646505892094849) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71b72107a070921c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (531774640924792882514260974300614339112263909718177826171330342508087558659758059220533272565073031607293806384589266313643958712946503905785643189391799770239 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (810322695919322177270807721535705126848674365808995330076249912095606638359551380579976326396543696825298814895837162303421346471859646335308781080193569095776847848853462607 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G012082P05AtanSeries.lo) = N3.frac (810322695919322177270807721535705126848674365808995330076249912095606638359551380579976326396543696825298814895837162303421346471859646335308781080193569095776847848853462607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (531774640940417234072173533736219879754614620089271399427814107318205197610225465823140808114611698643727970936580790441987412327436320076911593646505892094849 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (162064539184162446310314874453550677916695568755075943605099464510047045230532198635854948456608072962374041964243322318017912971773414653306794214850118681096725589855045309 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G012082P05AtanSeries.hi) = N3.frac (162064539184162446310314874453550677916695568755075943605099464510047045230532198635854948456608072962374041964243322318017912971773414653306794214850118681096725589855045309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082P05AtanShifted.lo = N3.frac (810322695919322177270807721535705126848674365808995330076249912095606638359551380579976326396543696825298814895837162303421346471859646335308781080193569095776847848853462607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c3eb7d3b14fe025
  have hBridge21 : q11EdgeS004G012082P05AtanShifted.hi = N3.frac (162064539184162446310314874453550677916695568755075943605099464510047045230532198635854948456608072962374041964243322318017912971773414653306794214850118681096725589855045309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b29d2cf78b0f927
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (810322695919322177270807721535705126848674365808995330076249912095606638359551380579976326396543696825298814895837162303421346471859646335308781080193569095776847848853462607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (810322695919322177270807721535705126848674365808995330076249912095606638359551380579976326396543696825298814895837162303421346471859646335308781080193569095776847848853462607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G012082P05AtanSeries.lo) = q11EdgeS004G012082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (162064539184162446310314874453550677916695568755075943605099464510047045230532198635854948456608072962374041964243322318017912971773414653306794214850118681096725589855045309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (162064539184162446310314874453550677916695568755075943605099464510047045230532198635854948456608072962374041964243322318017912971773414653306794214850118681096725589855045309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G012082P05AtanSeries.hi) = q11EdgeS004G012082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9adfb0f9167f4c84 : q11EdgeS004G012082P05AtanPositive.lo = N3.frac (352632638114959707689084428387902621126180715998966868792406809416011113751350060311002961492278312626218776391264524224431625149553965244628845162452435633202939293081532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_797a313b5f610028 : q11EdgeS004G012082P05AtanPositive.hi = N3.frac (1763163190576288592734380452667821463395415065177529798789703604254906926185541850802973798173390929191260660287747645562096438061806472232069981990825280671837431206121841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P05AtanPositive_exact : atanP q11EdgeS004G012082P05AtanMagnitude = q11EdgeS004G012082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082P05AtanMagnitude q11EdgeS004G012082P05AtanReduced q11EdgeS004G012082P05AtanShifted q11EdgeS004G012082P05AtanPositive
    q11EdgeS004G012082P05AtanReduced_exact q11EdgeS004G012082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P05AtanMagnitude = N3.frac (272537688292984326721) (146983483975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (146983483975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146983483974999999999 rfl
  have hInt7 : (1 : Int) * 146983483975000000000 < (272537688292984326721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125554204317984326720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082P05AtanShifted.lo = N3.frac (810322695919322177270807721535705126848674365808995330076249912095606638359551380579976326396543696825298814895837162303421346471859646335308781080193569095776847848853462607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c3eb7d3b14fe025
  have hBridge24 : q11EdgeS004G012082P05AtanShifted.hi = N3.frac (162064539184162446310314874453550677916695568755075943605099464510047045230532198635854948456608072962374041964243322318017912971773414653306794214850118681096725589855045309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b29d2cf78b0f927
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (162064539184162446310314874453550677916695568755075943605099464510047045230532198635854948456608072962374041964243322318017912971773414653306794214850118681096725589855045309 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (352632638114959707689084428387902621126180715998966868792406809416011113751350060311002961492278312626218776391264524224431625149553965244628845162452435633202939293081532739 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P05AtanShifted.hi) = N3.frac (352632638114959707689084428387902621126180715998966868792406809416011113751350060311002961492278312626218776391264524224431625149553965244628845162452435633202939293081532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (810322695919322177270807721535705126848674365808995330076249912095606638359551380579976326396543696825298814895837162303421346471859646335308781080193569095776847848853462607 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1763163190576288592734380452667821463395415065177529798789703604254906926185541850802973798173390929191260660287747645562096438061806472232069981990825280671837431206121841073 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P05AtanShifted.lo) = N3.frac (1763163190576288592734380452667821463395415065177529798789703604254906926185541850802973798173390929191260660287747645562096438061806472232069981990825280671837431206121841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082P05AtanPositive.lo = N3.frac (352632638114959707689084428387902621126180715998966868792406809416011113751350060311002961492278312626218776391264524224431625149553965244628845162452435633202939293081532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9adfb0f9167f4c84
  have hBridge46 : q11EdgeS004G012082P05AtanPositive.hi = N3.frac (1763163190576288592734380452667821463395415065177529798789703604254906926185541850802973798173390929191260660287747645562096438061806472232069981990825280671837431206121841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_797a313b5f610028
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (352632638114959707689084428387902621126180715998966868792406809416011113751350060311002961492278312626218776391264524224431625149553965244628845162452435633202939293081532739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (352632638114959707689084428387902621126180715998966868792406809416011113751350060311002961492278312626218776391264524224431625149553965244628845162452435633202939293081532739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P05AtanShifted.hi) = q11EdgeS004G012082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1763163190576288592734380452667821463395415065177529798789703604254906926185541850802973798173390929191260660287747645562096438061806472232069981990825280671837431206121841073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1763163190576288592734380452667821463395415065177529798789703604254906926185541850802973798173390929191260660287747645562096438061806472232069981990825280671837431206121841073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P05AtanShifted.lo) = q11EdgeS004G012082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082P05AtanValue_exact : atanI q11EdgeS004G012082P05AtanArgument = q11EdgeS004G012082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082P05AtanArgument q11EdgeS004G012082P05AtanMagnitude q11EdgeS004G012082P05AtanPositive q11EdgeS004G012082P05AtanValue
    q11EdgeS004G012082P05AtanMagnitude_exact q11EdgeS004G012082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P05AtanArgument = N3.frac (272537688292984326721) (146983483975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (146983483975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146983483974999999999 rfl
  have hInt7 : (0 : Int) * 146983483975000000000 ≤ (272537688292984326721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272537688292984326721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P05AtanPositive.lo = N3.frac (352632638114959707689084428387902621126180715998966868792406809416011113751350060311002961492278312626218776391264524224431625149553965244628845162452435633202939293081532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9adfb0f9167f4c84
  have hBridge10 : q11EdgeS004G012082P05AtanPositive.hi = N3.frac (1763163190576288592734380452667821463395415065177529798789703604254906926185541850802973798173390929191260660287747645562096438061806472232069981990825280671837431206121841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_797a313b5f610028
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1183287899271 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (352632638114959707689084428387902621126180715998966868792406809416011113751350060311002961492278312626218776391264524224431625149553965244628845162452435633202939293081532739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 48665848677715343220081995546783270183481626335233629205880390117802528256247610192316594559488726523839765489436851339257469960986871997766556190564965083786796942925758464 rfl
  have hInt13 : (352632638114959707689084428387902621126180715998966868792406809416011113751350060311002961492278312626218776391264524224431625149553965244628845162452435633202939293081532739 : Int) * 1099511627776 < ((1183287899271 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 279000551172688457968238293105659404953404242473677156221397075828620464763860312751498741682334279606963991591731911768765177419256255846871629421131572516213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G012082P05AtanPositive.lo) = N3.frac (1183287899271) 1099511627776 := root129_rdn_cert (1183287899271 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1183287899273 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1763163190576288592734380452667821463395415065177529798789703604254906926185541850802973798173390929191260660287747645562096438061806472232069981990825280671837431206121841073 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 243329260863720202444335062995094533905763072479246592854930478230683998396956959686994483882390999188073877698496958588872059493170721789248005804241730289444454360204443647 rfl
  have hInt17 : (1763163190576288592734380452667821463395415065177529798789703604254906926185541850802973798173390929191260660287747645562096438061806472232069981990825280671837431206121841073 : Int) * 1099511627776 ≤ (1183287899273 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1395002738388298803497266380267118841778666271565307334281456851501430966703582655032082197326724031465944907707346856951241177408044917433942922254240957710555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G012082P05AtanPositive.hi) = N3.frac (1183287899273) 1099511627776 := root129_rup_cert (1183287899273 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082P05AtanValue.lo = N3.frac (1183287899271) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G012082P05AtanValue.hi = N3.frac (1183287899273) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1183287899271 : Int) * 1099511627776 = (1183287899271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082P05AtanPositive.lo) = q11EdgeS004G012082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1183287899273 : Int) * 1099511627776 = (1183287899273 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082P05AtanPositive.hi) = q11EdgeS004G012082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082P05 : EV := ⟨⟨((-68526346013 : Rat) / 1099511627776), ((-68526346009 : Rat) / 1099511627776)⟩, ⟨((815215196463 : Rat) / 2199023255552), ((815215196465 : Rat) / 2199023255552)⟩, ⟨((1183287899271 : Rat) / 1099511627776), ((1183287899273 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G012082P05AtU_exact : edge q11EdgeS004G012082P05U q11EdgeS004G012082Y = q11EdgeS004G012082P05 := by
  refine q11Edge082_exact q11EdgeS004G012082P05U q11EdgeS004G012082Y q11EdgeS004G012082P05LogArgument q11EdgeS004G012082P05AtanArgument q11EdgeS004G012082P05LogValue q11EdgeS004G012082P05AtanValue q11EdgeS004G012082P05
    q11EdgeS004G012082P05LogArgument_exact q11EdgeS004G012082P05AtanArgument_exact q11EdgeS004G012082P05LogValue_exact q11EdgeS004G012082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P05U = N3.frac (3542989947808796247373) (2778492052468985322500) := rfl
  have hBridge5 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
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
  have hInt17 : 0 < (2778492052468985322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2778492052468985322499 rfl
  have hInt18 : (0 : Int) * 2778492052468985322500 ≤ (3542989947808796247373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3542989947808796247373 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082P05LogValue.lo = N3.frac (815215196463) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G012082P05LogValue.hi = N3.frac (815215196465) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (815215196463 : Int) * (2199023255552 : Int) = (815215196463 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.lo) = N3.frac (815215196463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (815215196465 : Int) * (2199023255552 : Int) = (815215196465 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.hi) = N3.frac (815215196465) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082P05AtanValue.lo = N3.frac (1183287899271) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G012082P05AtanValue.hi = N3.frac (1183287899273) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((815215196463 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1383808059089 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1383808059089) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6109968638745706503394054635520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3542989947808796247373 : Int) * (-1383808059089 : Int) * (6109968638745706503394054635520000 : Int) = (-4902818043049127743558697845023197 : Int) * 2778492052468985322500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4902818043049127743558697845023197) (6109968638745706503394054635520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (1183287899271 : Int) * (9546825998040166411553210368 : Int) = (7065653480450111733965390625 : Int) * 1111396820987594129 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082P05AtanValue.lo) = N3.frac (7065653480450111733965390625) (9546825998040166411553210368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6109968638745706503394054635520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6109968638745706503394054635520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4902818043049127743558697845023197 : Int) * 9546825998040166411553210368 + (7065653480450111733965390625 : Int) * 6109968638745706503394054635520000) * (6109968638745706503394054635520000 : Int) = (-380799815561056233820847845023197 : Int) * 6109968638745706503394054635520000 * 9546825998040166411553210368 := rfl
  have hBridge57 : ((q11EdgeS004G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P05AtanValue.lo)) = N3.frac (-380799815561056233820847845023197) (6109968638745706503394054635520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((815215196465 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1383808059087 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1383808059087) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6109968638745706503394054635520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3542989947808796247373 : Int) * (-1383808059087 : Int) * (6109968638745706503394054635520000 : Int) = (-4902818043042041763663080252528451 : Int) * 2778492052468985322500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4902818043042041763663080252528451) (6109968638745706503394054635520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (1183287899273 : Int) * (9546825998040166411553210368 : Int) = (7065653480462054142038359375 : Int) * 1111396820987594129 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082P05AtanValue.hi) = N3.frac (7065653480462054142038359375) (9546825998040166411553210368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6109968638745706503394054635520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6109968638745706503394054635520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4902818043042041763663080252528451 : Int) * 9546825998040166411553210368 + (7065653480462054142038359375 : Int) * 6109968638745706503394054635520000) * (6109968638745706503394054635520000 : Int) = (-380799815546327112758530252528451 : Int) * 6109968638745706503394054635520000 * 9546825998040166411553210368 := rfl
  have hBridge77 : ((q11EdgeS004G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P05AtanValue.hi)) = N3.frac (-380799815546327112758530252528451) (6109968638745706503394054635520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6109968638745706503394054635520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-68526346013 : Int) * 6109968638745706503394054635520000 ≤ (-380799815561056233820847845023197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2929367807492868794793006232240128 rfl
  have hInt80 : (-380799815561056233820847845023197 : Int) * 1099511627776 < ((-68526346013 : Int)+1) * 6109968638745706503394054635520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3180600831252837708601048403279871 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P05AtanValue.lo))) = N3.frac (-68526346013) 1099511627776 := root129_rdn_cert (-68526346013 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6109968638745706503394054635520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-68526346009 : Int)-1) * 6109968638745706503394054635520000 < (-380799815546327112758530252528451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794301766194331743590457513345023 rfl
  have hInt84 : (-380799815546327112758530252528451 : Int) * 1099511627776 ≤ (-68526346009 : Int) * 6109968638745706503394054635520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5315666872551374759803597122174976 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P05AtanValue.hi))) = N3.frac (-68526346009) 1099511627776 := root129_rup_cert (-68526346009 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082P05.g.lo = N3.frac (-68526346013) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-68526346013 : Int) * 1099511627776 = (-68526346013 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P05AtanValue.lo))) = q11EdgeS004G012082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082P05.g.hi = N3.frac (-68526346009) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-68526346009 : Int) * 1099511627776 = (-68526346009 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P05AtanValue.hi))) = q11EdgeS004G012082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082P05.l.lo = N3.frac (815215196463) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815215196463 : Int) * 2199023255552 = (815215196463 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.lo) = q11EdgeS004G012082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082P05.l.hi = N3.frac (815215196465) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (815215196465 : Int) * 2199023255552 = (815215196465 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P05LogValue.hi) = q11EdgeS004G012082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082P05.a.lo = N3.frac (1183287899271) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1183287899271 : Int) * 1099511627776 = (1183287899271 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G012082P05AtanValue.lo = q11EdgeS004G012082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082P05.a.hi = N3.frac (1183287899273) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1183287899273 : Int) * 1099511627776 = (1183287899273 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G012082P05AtanValue.hi = q11EdgeS004G012082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082P05_exact : edge (q11EdgeS004G012082X - pinnedEdge 5) q11EdgeS004G012082Y = q11EdgeS004G012082P05 := by
  rw [q11EdgeS004G012082P05U_exact]
  exact q11EdgeS004G012082P05AtU_exact

end Li2Lean.P0.Q11Data
end
