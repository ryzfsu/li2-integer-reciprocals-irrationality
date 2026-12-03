/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G006.Coordinates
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
def q11EdgeS004G006082P05U : Rat := ((901995693766809714893 : Rat) / 678774196481847722500)
def q11EdgeS004G006082P05LogArgument : Rat := ((989844521430404395932491300552283946001449 : Rat) / 460734409809578017100914447678437006250000)
def q11EdgeS004G006082P05AtanArgument : Rat := ((901995693766809714893 : Rat) / 419819353837500000000)
theorem q11EdgeS004G006082P05U_exact : q11EdgeS004G006082X - pinnedEdge 5 = q11EdgeS004G006082P05U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 32 - (28 : Int) * 1357548392963695445000) * (678774196481847722500 : Int) = (901995693766809714893 : Int) * 1357548392963695445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G006082X - pinnedEdge 5) = N3.frac (901995693766809714893) (678774196481847722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082P05U = N3.frac (901995693766809714893) (678774196481847722500) := rfl
  have hInt9 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (901995693766809714893 : Int) * 678774196481847722500 = (901995693766809714893 : Int) * 678774196481847722500 := rfl
  have hBridge12 : (q11EdgeS004G006082X - pinnedEdge 5) = q11EdgeS004G006082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082P05LogArgument_exact : q11EdgeS004G006082P05U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082P05LogArgument := by
  have hBridge1 : q11EdgeS004G006082P05U = N3.frac (901995693766809714893) (678774196481847722500) := rfl
  have hInt2 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (901995693766809714893 : Int) * (901995693766809714893 : Int) * (460734409809578017100914447678437006250000 : Int) = (813596231573868369956085050552283946001449 : Int) * 678774196481847722500 * 678774196481847722500 := rfl
  have hBridge6 : (q11EdgeS004G006082P05U * q11EdgeS004G006082P05U) = N3.frac (813596231573868369956085050552283946001449) (460734409809578017100914447678437006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05U ^ 2) = (q11EdgeS004G006082P05U * q11EdgeS004G006082P05U) := pow_two q11EdgeS004G006082P05U
  have hBridge8 : (q11EdgeS004G006082P05U ^ 2) = N3.frac (813596231573868369956085050552283946001449) (460734409809578017100914447678437006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt10 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167927741535000000 : Int) * (167927741535000000 : Int) * (73717505569532482736146311628549921 : Int) = (28199726377045764156225000000000000 : Int) * 271509678592739089 * 271509678592739089 := rfl
  have hBridge14 : (q11EdgeS004G006082Y * q11EdgeS004G006082Y) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G006082Y ^ 2) = (q11EdgeS004G006082Y * q11EdgeS004G006082Y) := pow_two q11EdgeS004G006082Y
  have hBridge16 : (q11EdgeS004G006082Y ^ 2) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := hBridge15.trans hBridge14
  have hInt17 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((813596231573868369956085050552283946001449 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 460734409809578017100914447678437006250000) * (460734409809578017100914447678437006250000 : Int) = (989844521430404395932491300552283946001449 : Int) * 460734409809578017100914447678437006250000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082P05U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (989844521430404395932491300552283946001449) (460734409809578017100914447678437006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082P05LogArgument = N3.frac (989844521430404395932491300552283946001449) (460734409809578017100914447678437006250000) := rfl
  have hInt23 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (989844521430404395932491300552283946001449 : Int) * 460734409809578017100914447678437006250000 = (989844521430404395932491300552283946001449 : Int) * 460734409809578017100914447678437006250000 := rfl
  have hBridge26 : ((q11EdgeS004G006082P05U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082P05AtanArgument_exact : q11EdgeS004G006082P05U / q11EdgeS004G006082Y = q11EdgeS004G006082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G006082P05U = N3.frac (901995693766809714893) (678774196481847722500) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (419819353837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (901995693766809714893 : Int) * 271509678592739089 * (419819353837500000000 : Int) = (901995693766809714893 : Int) * 678774196481847722500 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082P05U / q11EdgeS004G006082Y) = N3.frac (901995693766809714893) (419819353837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082P05AtanArgument = N3.frac (901995693766809714893) (419819353837500000000) := rfl
  have hInt10 : (419819353837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (419819353837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (901995693766809714893 : Int) * 419819353837500000000 = (901995693766809714893 : Int) * 419819353837500000000 := rfl
  have hBridge13 : (q11EdgeS004G006082P05U / q11EdgeS004G006082Y) = q11EdgeS004G006082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082P05LogK : Int := 1
def q11EdgeS004G006082P05LogDown : Rat := ((1181098630611 : Rat) / 1099511627776)
def q11EdgeS004G006082P05LogUp : Rat := ((295274657653 : Rat) / 274877906944)
def q11EdgeS004G006082P05LogY : Rat := ((81587002835 : Rat) / 2280610258387)
theorem q11EdgeS004G006082P05LogK_exact : logRed q11EdgeS004G006082P05LogArgument = q11EdgeS004G006082P05LogK := by
  have hBridge1 : q11EdgeS004G006082P05LogArgument = N3.frac (989844521430404395932491300552283946001449) (460734409809578017100914447678437006250000) := rfl
  have hInt2 : (460734409809578017100914447678437006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (146031486946484918650787560270294615771049 : Int) * 989844521430404395932491300552283946001449 + (-313734907210546166928645341645613476004577 : Int) * 460734409809578017100914447678437006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082P05LogArgument.num = (989844521430404395932491300552283946001449 : Int) ∧ q11EdgeS004G006082P05LogArgument.den = (460734409809578017100914447678437006250000 : Nat) := N3.canonical hInt2 (146031486946484918650787560270294615771049) (-313734907210546166928645341645613476004577) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 989844521430404395932491300552283946001449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (989844521430404395932491300552283946001449 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 989844521430404395932491300552283946001449 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 460734409809578017100914447678437006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (460734409809578017100914447678437006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 460734409809578017100914447678437006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (921468819619156034201828895356874012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (989844521430404395932491300552283946001449 : Int) * 1 * (921468819619156034201828895356874012500000 : Int) = (989844521430404395932491300552283946001449 : Int) * 460734409809578017100914447678437006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082P05LogArgument / pow2z (1 : Int)) = N3.frac (989844521430404395932491300552283946001449) (921468819619156034201828895356874012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (921468819619156034201828895356874012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921468819619156034201828895356874012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (989844521430404395932491300552283946001449 : Int) * 3 ≤ (4 : Int) * 921468819619156034201828895356874012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 716341714185410949009841679770644211995653 rfl
  have hBridge42 : (q11EdgeS004G006082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (921468819619156034201828895356874012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921468819619156034201828895356874012499999 rfl
  have hInt45 : (2 : Int) * 921468819619156034201828895356874012500000 ≤ (989844521430404395932491300552283946001449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1126595925052901119393816110943103813004347 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G006082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G006082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 989844521430404395932491300552283946001449 : Int) - (Nat.log2 460734409809578017100914447678437006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G006082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G006082P05LogDown_exact : rdn (q11EdgeS004G006082P05LogArgument / pow2z q11EdgeS004G006082P05LogK) = q11EdgeS004G006082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G006082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P05LogArgument = N3.frac (989844521430404395932491300552283946001449) (460734409809578017100914447678437006250000) := rfl
  have hInt10 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921468819619156034201828895356874012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (989844521430404395932491300552283946001449 : Int) * 1 * (921468819619156034201828895356874012500000 : Int) = (989844521430404395932491300552283946001449 : Int) * 460734409809578017100914447678437006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P05LogArgument / pow2z q11EdgeS004G006082P05LogK) = N3.frac (989844521430404395932491300552283946001449) (921468819619156034201828895356874012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (921468819619156034201828895356874012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1181098630611 : Int) * 921468819619156034201828895356874012500000 ≤ (989844521430404395932491300552283946001449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179890730361914579466256953202779807147424 rfl
  have hInt18 : (989844521430404395932491300552283946001449 : Int) * 1099511627776 < ((1181098630611 : Int)+1) * 921468819619156034201828895356874012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741578089257241454735571942154094205352575 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082P05LogArgument / pow2z q11EdgeS004G006082P05LogK)) = N3.frac (1181098630611) 1099511627776 := root129_rdn_cert (1181098630611 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P05LogDown = N3.frac (1181098630611) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1181098630611 : Int) * 1099511627776 = (1181098630611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082P05LogArgument / pow2z q11EdgeS004G006082P05LogK)) = q11EdgeS004G006082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P05LogUp_exact : rup (q11EdgeS004G006082P05LogArgument / pow2z q11EdgeS004G006082P05LogK) = q11EdgeS004G006082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G006082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P05LogArgument = N3.frac (989844521430404395932491300552283946001449) (460734409809578017100914447678437006250000) := rfl
  have hInt10 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921468819619156034201828895356874012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (989844521430404395932491300552283946001449 : Int) * 1 * (921468819619156034201828895356874012500000 : Int) = (989844521430404395932491300552283946001449 : Int) * 460734409809578017100914447678437006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P05LogArgument / pow2z q11EdgeS004G006082P05LogK) = N3.frac (989844521430404395932491300552283946001449) (921468819619156034201828895356874012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (921468819619156034201828895356874012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1181098630612 : Int)-1) * 921468819619156034201828895356874012500000 < (989844521430404395932491300552283946001449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179890730361914579466256953202779807147423 rfl
  have hInt18 : (989844521430404395932491300552283946001449 : Int) * 1099511627776 ≤ (1181098630612 : Int) * 921468819619156034201828895356874012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741578089257241454735571942154094205352576 rfl
  have hBridge19 : (rup (q11EdgeS004G006082P05LogArgument / pow2z q11EdgeS004G006082P05LogK)) = N3.frac (1181098630612) 1099511627776 := root129_rup_cert (1181098630612 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P05LogUp = N3.frac (295274657653) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1181098630612 : Int) * 274877906944 = (295274657653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082P05LogArgument / pow2z q11EdgeS004G006082P05LogK)) = q11EdgeS004G006082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P05LogY_exact : logCoordinate q11EdgeS004G006082P05LogDown = q11EdgeS004G006082P05LogY := by
  have hBridge1 : q11EdgeS004G006082P05LogDown = N3.frac (1181098630611) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1181098630611 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (81587002835 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082P05LogDown - (1 : Rat)) = N3.frac (81587002835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1181098630611 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2280610258387 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082P05LogDown + (1 : Rat)) = N3.frac (2280610258387) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81587002835 : Int) * 1099511627776 * (2280610258387 : Int) = (81587002835 : Int) * 1099511627776 * (2280610258387 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082P05LogDown - (1 : Rat)) / (q11EdgeS004G006082P05LogDown + (1 : Rat))) = N3.frac (81587002835) (2280610258387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082P05LogDown = ((q11EdgeS004G006082P05LogDown - (1 : Rat)) / (q11EdgeS004G006082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082P05LogDown = N3.frac (81587002835) (2280610258387) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt23 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81587002835 : Int) * 2280610258387 = (81587002835 : Int) * 2280610258387 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082P05LogDown = q11EdgeS004G006082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082P05LogH0 : Rat := ((2638938938511715167186487878001047012308978436558880888687107912991437903849641697876715349051943578907677679042105597776490332 : Rat) / 2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357)
def q11EdgeS004G006082P05LogH1 : Rat := ((169182028948100074210953607982675587685978403421638779346383898338203051068508277840287024403729101991 : Rat) / 507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453)
def q11EdgeS004G006082P05LogH2 : Rat := ((97597095792668066452794486221315069330342773648546707618650547666625761442912 : Rat) / 487539356607025280426967484455395675286005610765052402195075323452532349045185)
def q11EdgeS004G006082P05LogH3 : Rat := ((2680846946526794983272528388884288450714382847555039 : Rat) / 18747248173529808865863673048669340887343780611207173)
def q11EdgeS004G006082P05LogH4 : Rat := ((57272922608544592624594484 : Rat) / 514917131915341871480335131)
def q11EdgeS004G006082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P05LogP1 : Rat := ((6656439031598298037225 : Rat) / 5201183150660018903841769)
def q11EdgeS004G006082P05LogP2 : Rat := ((44308180581385287775668322399297287485700625 : Rat) / 27052306166709680903122183331413190313627389049361)
def q11EdgeS004G006082P05LogP3 : Rat := ((294934702641038799073979470376648174796353564453055614191455765625 : Rat) / 140703999020786516717739533753360945248486467753261876535375273723674559609)
def q11EdgeS004G006082P05LogP4 : Rat := ((1963214866432648298241076140328862246365651977356330609217079369640752949313847125390625 : Rat) / 731827268937398629699353024559799257393100032315266020150900236515009200927732105099244099294508321)
def q11EdgeS004G006082P05LogP5 : Rat := ((13068020064336319466345221882424244107161200667854981229842308215824351460844159417162912017119294398916015625 : Rat) / 3806367660390735989470941844835999375138590274238103295970941617368042809043764649778448593328743489642861212169830837859849)
def q11EdgeS004G006082P05LogP6 : Rat := ((86986478821957978761574764017518937072091107708401983032346716803699054506016132117171040857265381658032089934804247691054931640625 : Rat) / 19797615340441493055364692556243594493307782417394514134743662524650970786395561225385702107225574608092734544886515289797792319351164739280094232881)
theorem q11EdgeS004G006082P05LogH6_exact : hsum (q11EdgeS004G006082P05LogY ^ 2) 6 0 = q11EdgeS004G006082P05LogH6 := by
  have hBridge1 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt2 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge6 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge8 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082P05LogH5_exact : hsum (q11EdgeS004G006082P05LogY ^ 2) 5 1 = q11EdgeS004G006082P05LogH5 := by
  have hBridge1 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt2 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge6 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge8 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6656439031598298037225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5201183150660018903841769 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH6)) = q11EdgeS004G006082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P05LogY ^ 2) 5 0 q11EdgeS004G006082P05LogH6 q11EdgeS004G006082P05LogH5 q11EdgeS004G006082P05LogH6_exact hBridge32
theorem q11EdgeS004G006082P05LogH4_exact : hsum (q11EdgeS004G006082P05LogY ^ 2) 4 2 = q11EdgeS004G006082P05LogH4 := by
  have hBridge1 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt2 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge6 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge8 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P05LogH4 = N3.frac (57272922608544592624594484) (514917131915341871480335131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57213014657260207942259459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6656439031598298037225 : Int) * (1 : Int) * (57213014657260207942259459 : Int) = (6656439031598298037225 : Int) * 5201183150660018903841769 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH5) = N3.frac (6656439031598298037225) (57213014657260207942259459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57213014657260207942259459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (514917131915341871480335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57213014657260207942259459 + (6656439031598298037225 : Int) * 9) * (514917131915341871480335131 : Int) = (57272922608544592624594484 : Int) * 9 * 57213014657260207942259459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH5)) = N3.frac (57272922608544592624594484) (514917131915341871480335131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (514917131915341871480335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (514917131915341871480335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57272922608544592624594484 : Int) * 514917131915341871480335131 = (57272922608544592624594484 : Int) * 514917131915341871480335131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH5)) = q11EdgeS004G006082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P05LogY ^ 2) 4 1 q11EdgeS004G006082P05LogH5 q11EdgeS004G006082P05LogH4 q11EdgeS004G006082P05LogH5_exact hBridge32
theorem q11EdgeS004G006082P05LogH3_exact : hsum (q11EdgeS004G006082P05LogY ^ 2) 3 3 = q11EdgeS004G006082P05LogH3 := by
  have hBridge1 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt2 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge6 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge8 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P05LogH3 = N3.frac (2680846946526794983272528388884288450714382847555039) (18747248173529808865863673048669340887343780611207173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P05LogH4 = N3.frac (57272922608544592624594484) (514917131915341871480335131) := rfl
  have hInt19 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (514917131915341871480335131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2678178310504258409409096149809905841049111515886739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6656439031598298037225 : Int) * (57272922608544592624594484 : Int) * (2678178310504258409409096149809905841049111515886739 : Int) = (381233717505224837633177010626087095038761666900 : Int) * 5201183150660018903841769 * 514917131915341871480335131 := rfl
  have hBridge23 : ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH4) = N3.frac (381233717505224837633177010626087095038761666900) (2678178310504258409409096149809905841049111515886739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2678178310504258409409096149809905841049111515886739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18747248173529808865863673048669340887343780611207173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2678178310504258409409096149809905841049111515886739 + (381233717505224837633177010626087095038761666900 : Int) * 7) * (18747248173529808865863673048669340887343780611207173 : Int) = (2680846946526794983272528388884288450714382847555039 : Int) * 7 * 2678178310504258409409096149809905841049111515886739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH4)) = N3.frac (2680846946526794983272528388884288450714382847555039) (18747248173529808865863673048669340887343780611207173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18747248173529808865863673048669340887343780611207173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18747248173529808865863673048669340887343780611207173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2680846946526794983272528388884288450714382847555039 : Int) * 18747248173529808865863673048669340887343780611207173 = (2680846946526794983272528388884288450714382847555039 : Int) * 18747248173529808865863673048669340887343780611207173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH4)) = q11EdgeS004G006082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P05LogY ^ 2) 3 2 q11EdgeS004G006082P05LogH4 q11EdgeS004G006082P05LogH3 q11EdgeS004G006082P05LogH4_exact hBridge32
theorem q11EdgeS004G006082P05LogH2_exact : hsum (q11EdgeS004G006082P05LogY ^ 2) 2 4 = q11EdgeS004G006082P05LogH2 := by
  have hBridge1 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt2 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge6 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge8 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P05LogH2 = N3.frac (97597095792668066452794486221315069330342773648546707618650547666625761442912) (487539356607025280426967484455395675286005610765052402195075323452532349045185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P05LogH3 = N3.frac (2680846946526794983272528388884288450714382847555039) (18747248173529808865863673048669340887343780611207173) := rfl
  have hInt19 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18747248173529808865863673048669340887343780611207173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97507871321405056085393496891079135057201122153010480439015064690506469809037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6656439031598298037225 : Int) * (2680846946526794983272528388884288450714382847555039 : Int) * (97507871321405056085393496891079135057201122153010480439015064690506469809037 : Int) = (17844894252602073480197866047186854628330299107245435927096595223858326775 : Int) * 5201183150660018903841769 * 18747248173529808865863673048669340887343780611207173 := rfl
  have hBridge23 : ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH3) = N3.frac (17844894252602073480197866047186854628330299107245435927096595223858326775) (97507871321405056085393496891079135057201122153010480439015064690506469809037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97507871321405056085393496891079135057201122153010480439015064690506469809037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (487539356607025280426967484455395675286005610765052402195075323452532349045185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97507871321405056085393496891079135057201122153010480439015064690506469809037 + (17844894252602073480197866047186854628330299107245435927096595223858326775 : Int) * 5) * (487539356607025280426967484455395675286005610765052402195075323452532349045185 : Int) = (97597095792668066452794486221315069330342773648546707618650547666625761442912 : Int) * 5 * 97507871321405056085393496891079135057201122153010480439015064690506469809037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH3)) = N3.frac (97597095792668066452794486221315069330342773648546707618650547666625761442912) (487539356607025280426967484455395675286005610765052402195075323452532349045185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (487539356607025280426967484455395675286005610765052402195075323452532349045185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (487539356607025280426967484455395675286005610765052402195075323452532349045185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97597095792668066452794486221315069330342773648546707618650547666625761442912 : Int) * 487539356607025280426967484455395675286005610765052402195075323452532349045185 = (97597095792668066452794486221315069330342773648546707618650547666625761442912 : Int) * 487539356607025280426967484455395675286005610765052402195075323452532349045185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH3)) = q11EdgeS004G006082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P05LogY ^ 2) 2 3 q11EdgeS004G006082P05LogH3 q11EdgeS004G006082P05LogH2 q11EdgeS004G006082P05LogH3_exact hBridge32
theorem q11EdgeS004G006082P05LogH1_exact : hsum (q11EdgeS004G006082P05LogY ^ 2) 1 5 = q11EdgeS004G006082P05LogH1 := by
  have hBridge1 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt2 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge6 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge8 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P05LogH1 = N3.frac (169182028948100074210953607982675587685978403421638779346383898338203051068508277840287024403729101991) (507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P05LogH2 = N3.frac (97597095792668066452794486221315069330342773648546707618650547666625761442912) (487539356607025280426967484455395675286005610765052402195075323452532349045185) := rfl
  have hInt19 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (487539356607025280426967484455395675286005610765052402195075323452532349045185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6656439031598298037225 : Int) * (97597095792668066452794486221315069330342773648546707618650547666625761442912 : Int) * (507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453 : Int) = (129929823560990750403059309361959228172295956812328691525943703235925654202161562361637466697679840 : Int) * 5201183150660018903841769 * 487539356607025280426967484455395675286005610765052402195075323452532349045185 := rfl
  have hBridge23 : ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH2) = N3.frac (129929823560990750403059309361959228172295956812328691525943703235925654202161562361637466697679840) (507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453 + (129929823560990750403059309361959228172295956812328691525943703235925654202161562361637466697679840 : Int) * 3) * (507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453 : Int) = (169182028948100074210953607982675587685978403421638779346383898338203051068508277840287024403729101991 : Int) * 3 * 507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH2)) = N3.frac (169182028948100074210953607982675587685978403421638779346383898338203051068508277840287024403729101991) (507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169182028948100074210953607982675587685978403421638779346383898338203051068508277840287024403729101991 : Int) * 507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453 = (169182028948100074210953607982675587685978403421638779346383898338203051068508277840287024403729101991 : Int) * 507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH2)) = q11EdgeS004G006082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P05LogY ^ 2) 1 4 q11EdgeS004G006082P05LogH2 q11EdgeS004G006082P05LogH1 q11EdgeS004G006082P05LogH2_exact hBridge32
theorem q11EdgeS004G006082P05LogH0_exact : hsum (q11EdgeS004G006082P05LogY ^ 2) 0 6 = q11EdgeS004G006082P05LogH0 := by
  have hBridge1 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt2 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge6 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge8 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P05LogH0 = N3.frac (2638938938511715167186487878001047012308978436558880888687107912991437903849641697876715349051943578907677679042105597776490332) (2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P05LogH1 = N3.frac (169182028948100074210953607982675587685978403421638779346383898338203051068508277840287024403729101991) (507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453) := rfl
  have hInt19 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6656439031598298037225 : Int) * (169182028948100074210953607982675587685978403421638779346383898338203051068508277840287024403729101991 : Int) * (2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357 : Int) = (1126149860935126483125179529699445337935376511875304579245372155384237182312795580250473875124340585174859008412827139614975 : Int) * 5201183150660018903841769 * 507156297373617250381651646019940885373418322394479351964573863904901376242918348833776160811094266453 := rfl
  have hBridge23 : ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH1) = N3.frac (1126149860935126483125179529699445337935376511875304579245372155384237182312795580250473875124340585174859008412827139614975) (2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357 + (1126149860935126483125179529699445337935376511875304579245372155384237182312795580250473875124340585174859008412827139614975 : Int) * 1) * (2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357 : Int) = (2638938938511715167186487878001047012308978436558880888687107912991437903849641697876715349051943578907677679042105597776490332 : Int) * 1 * 2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH1)) = N3.frac (2638938938511715167186487878001047012308978436558880888687107912991437903849641697876715349051943578907677679042105597776490332) (2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2638938938511715167186487878001047012308978436558880888687107912991437903849641697876715349051943578907677679042105597776490332 : Int) * 2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357 = (2638938938511715167186487878001047012308978436558880888687107912991437903849641697876715349051943578907677679042105597776490332 : Int) * 2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P05LogY ^ 2) * q11EdgeS004G006082P05LogH1)) = q11EdgeS004G006082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P05LogY ^ 2) 0 5 q11EdgeS004G006082P05LogH1 q11EdgeS004G006082P05LogH0 q11EdgeS004G006082P05LogH1_exact hBridge32
theorem q11EdgeS004G006082P05LogP0_exact : (q11EdgeS004G006082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P05LogP0 := by
  have hBridge1 : q11EdgeS004G006082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082P05LogP1_exact : (q11EdgeS004G006082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P05LogP1 := by
  have hBridge1 : q11EdgeS004G006082P05LogP1 = N3.frac (6656439031598298037225) (5201183150660018903841769) := rfl
  have hBridge2 : q11EdgeS004G006082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt4 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge8 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge10 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6656439031598298037225 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 1 * 5201183150660018903841769 := rfl
  have hBridge15 : (q11EdgeS004G006082P05LogP0 * (q11EdgeS004G006082P05LogY ^ 2)) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6656439031598298037225 : Int) * 5201183150660018903841769 = (6656439031598298037225 : Int) * 5201183150660018903841769 := rfl
  have hBridge19 : (q11EdgeS004G006082P05LogP0 * (q11EdgeS004G006082P05LogY ^ 2)) = q11EdgeS004G006082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P05LogY ^ 2) 0 q11EdgeS004G006082P05LogP0 q11EdgeS004G006082P05LogP1 q11EdgeS004G006082P05LogP0_exact hBridge19
theorem q11EdgeS004G006082P05LogP2_exact : (q11EdgeS004G006082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P05LogP2 := by
  have hBridge1 : q11EdgeS004G006082P05LogP2 = N3.frac (44308180581385287775668322399297287485700625) (27052306166709680903122183331413190313627389049361) := rfl
  have hBridge2 : q11EdgeS004G006082P05LogP1 = N3.frac (6656439031598298037225) (5201183150660018903841769) := rfl
  have hBridge3 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt4 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge8 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge10 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge9.trans hBridge8
  have hInt11 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27052306166709680903122183331413190313627389049361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6656439031598298037225 : Int) * (6656439031598298037225 : Int) * (27052306166709680903122183331413190313627389049361 : Int) = (44308180581385287775668322399297287485700625 : Int) * 5201183150660018903841769 * 5201183150660018903841769 := rfl
  have hBridge15 : (q11EdgeS004G006082P05LogP1 * (q11EdgeS004G006082P05LogY ^ 2)) = N3.frac (44308180581385287775668322399297287485700625) (27052306166709680903122183331413190313627389049361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27052306166709680903122183331413190313627389049361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27052306166709680903122183331413190313627389049361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44308180581385287775668322399297287485700625 : Int) * 27052306166709680903122183331413190313627389049361 = (44308180581385287775668322399297287485700625 : Int) * 27052306166709680903122183331413190313627389049361 := rfl
  have hBridge19 : (q11EdgeS004G006082P05LogP1 * (q11EdgeS004G006082P05LogY ^ 2)) = q11EdgeS004G006082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P05LogY ^ 2) 1 q11EdgeS004G006082P05LogP1 q11EdgeS004G006082P05LogP2 q11EdgeS004G006082P05LogP1_exact hBridge19
theorem q11EdgeS004G006082P05LogP3_exact : (q11EdgeS004G006082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P05LogP3 := by
  have hBridge1 : q11EdgeS004G006082P05LogP3 = N3.frac (294934702641038799073979470376648174796353564453055614191455765625) (140703999020786516717739533753360945248486467753261876535375273723674559609) := rfl
  have hBridge2 : q11EdgeS004G006082P05LogP2 = N3.frac (44308180581385287775668322399297287485700625) (27052306166709680903122183331413190313627389049361) := rfl
  have hBridge3 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt4 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge8 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge10 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge9.trans hBridge8
  have hInt11 : (27052306166709680903122183331413190313627389049361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (140703999020786516717739533753360945248486467753261876535375273723674559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44308180581385287775668322399297287485700625 : Int) * (6656439031598298037225 : Int) * (140703999020786516717739533753360945248486467753261876535375273723674559609 : Int) = (294934702641038799073979470376648174796353564453055614191455765625 : Int) * 27052306166709680903122183331413190313627389049361 * 5201183150660018903841769 := rfl
  have hBridge15 : (q11EdgeS004G006082P05LogP2 * (q11EdgeS004G006082P05LogY ^ 2)) = N3.frac (294934702641038799073979470376648174796353564453055614191455765625) (140703999020786516717739533753360945248486467753261876535375273723674559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (140703999020786516717739533753360945248486467753261876535375273723674559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (140703999020786516717739533753360945248486467753261876535375273723674559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (294934702641038799073979470376648174796353564453055614191455765625 : Int) * 140703999020786516717739533753360945248486467753261876535375273723674559609 = (294934702641038799073979470376648174796353564453055614191455765625 : Int) * 140703999020786516717739533753360945248486467753261876535375273723674559609 := rfl
  have hBridge19 : (q11EdgeS004G006082P05LogP2 * (q11EdgeS004G006082P05LogY ^ 2)) = q11EdgeS004G006082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P05LogY ^ 2) 2 q11EdgeS004G006082P05LogP2 q11EdgeS004G006082P05LogP3 q11EdgeS004G006082P05LogP2_exact hBridge19
theorem q11EdgeS004G006082P05LogP4_exact : (q11EdgeS004G006082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P05LogP4 := by
  have hBridge1 : q11EdgeS004G006082P05LogP4 = N3.frac (1963214866432648298241076140328862246365651977356330609217079369640752949313847125390625) (731827268937398629699353024559799257393100032315266020150900236515009200927732105099244099294508321) := rfl
  have hBridge2 : q11EdgeS004G006082P05LogP3 = N3.frac (294934702641038799073979470376648174796353564453055614191455765625) (140703999020786516717739533753360945248486467753261876535375273723674559609) := rfl
  have hBridge3 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt4 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge8 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge10 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge9.trans hBridge8
  have hInt11 : (140703999020786516717739533753360945248486467753261876535375273723674559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (731827268937398629699353024559799257393100032315266020150900236515009200927732105099244099294508321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (294934702641038799073979470376648174796353564453055614191455765625 : Int) * (6656439031598298037225 : Int) * (731827268937398629699353024559799257393100032315266020150900236515009200927732105099244099294508321 : Int) = (1963214866432648298241076140328862246365651977356330609217079369640752949313847125390625 : Int) * 140703999020786516717739533753360945248486467753261876535375273723674559609 * 5201183150660018903841769 := rfl
  have hBridge15 : (q11EdgeS004G006082P05LogP3 * (q11EdgeS004G006082P05LogY ^ 2)) = N3.frac (1963214866432648298241076140328862246365651977356330609217079369640752949313847125390625) (731827268937398629699353024559799257393100032315266020150900236515009200927732105099244099294508321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (731827268937398629699353024559799257393100032315266020150900236515009200927732105099244099294508321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (731827268937398629699353024559799257393100032315266020150900236515009200927732105099244099294508321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1963214866432648298241076140328862246365651977356330609217079369640752949313847125390625 : Int) * 731827268937398629699353024559799257393100032315266020150900236515009200927732105099244099294508321 = (1963214866432648298241076140328862246365651977356330609217079369640752949313847125390625 : Int) * 731827268937398629699353024559799257393100032315266020150900236515009200927732105099244099294508321 := rfl
  have hBridge19 : (q11EdgeS004G006082P05LogP3 * (q11EdgeS004G006082P05LogY ^ 2)) = q11EdgeS004G006082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P05LogY ^ 2) 3 q11EdgeS004G006082P05LogP3 q11EdgeS004G006082P05LogP4 q11EdgeS004G006082P05LogP3_exact hBridge19
theorem q11EdgeS004G006082P05LogP5_exact : (q11EdgeS004G006082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P05LogP5 := by
  have hBridge1 : q11EdgeS004G006082P05LogP5 = N3.frac (13068020064336319466345221882424244107161200667854981229842308215824351460844159417162912017119294398916015625) (3806367660390735989470941844835999375138590274238103295970941617368042809043764649778448593328743489642861212169830837859849) := rfl
  have hBridge2 : q11EdgeS004G006082P05LogP4 = N3.frac (1963214866432648298241076140328862246365651977356330609217079369640752949313847125390625) (731827268937398629699353024559799257393100032315266020150900236515009200927732105099244099294508321) := rfl
  have hBridge3 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt4 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge8 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge10 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge9.trans hBridge8
  have hInt11 : (731827268937398629699353024559799257393100032315266020150900236515009200927732105099244099294508321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3806367660390735989470941844835999375138590274238103295970941617368042809043764649778448593328743489642861212169830837859849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1963214866432648298241076140328862246365651977356330609217079369640752949313847125390625 : Int) * (6656439031598298037225 : Int) * (3806367660390735989470941844835999375138590274238103295970941617368042809043764649778448593328743489642861212169830837859849 : Int) = (13068020064336319466345221882424244107161200667854981229842308215824351460844159417162912017119294398916015625 : Int) * 731827268937398629699353024559799257393100032315266020150900236515009200927732105099244099294508321 * 5201183150660018903841769 := rfl
  have hBridge15 : (q11EdgeS004G006082P05LogP4 * (q11EdgeS004G006082P05LogY ^ 2)) = N3.frac (13068020064336319466345221882424244107161200667854981229842308215824351460844159417162912017119294398916015625) (3806367660390735989470941844835999375138590274238103295970941617368042809043764649778448593328743489642861212169830837859849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3806367660390735989470941844835999375138590274238103295970941617368042809043764649778448593328743489642861212169830837859849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3806367660390735989470941844835999375138590274238103295970941617368042809043764649778448593328743489642861212169830837859849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13068020064336319466345221882424244107161200667854981229842308215824351460844159417162912017119294398916015625 : Int) * 3806367660390735989470941844835999375138590274238103295970941617368042809043764649778448593328743489642861212169830837859849 = (13068020064336319466345221882424244107161200667854981229842308215824351460844159417162912017119294398916015625 : Int) * 3806367660390735989470941844835999375138590274238103295970941617368042809043764649778448593328743489642861212169830837859849 := rfl
  have hBridge19 : (q11EdgeS004G006082P05LogP4 * (q11EdgeS004G006082P05LogY ^ 2)) = q11EdgeS004G006082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P05LogY ^ 2) 4 q11EdgeS004G006082P05LogP4 q11EdgeS004G006082P05LogP5 q11EdgeS004G006082P05LogP4_exact hBridge19
theorem q11EdgeS004G006082P05LogP6_exact : (q11EdgeS004G006082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P05LogP6 := by
  have hBridge1 : q11EdgeS004G006082P05LogP6 = N3.frac (86986478821957978761574764017518937072091107708401983032346716803699054506016132117171040857265381658032089934804247691054931640625) (19797615340441493055364692556243594493307782417394514134743662524650970786395561225385702107225574608092734544886515289797792319351164739280094232881) := rfl
  have hBridge2 : q11EdgeS004G006082P05LogP5 = N3.frac (13068020064336319466345221882424244107161200667854981229842308215824351460844159417162912017119294398916015625) (3806367660390735989470941844835999375138590274238103295970941617368042809043764649778448593328743489642861212169830837859849) := rfl
  have hBridge3 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hInt4 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge8 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge10 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge9.trans hBridge8
  have hInt11 : (3806367660390735989470941844835999375138590274238103295970941617368042809043764649778448593328743489642861212169830837859849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19797615340441493055364692556243594493307782417394514134743662524650970786395561225385702107225574608092734544886515289797792319351164739280094232881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13068020064336319466345221882424244107161200667854981229842308215824351460844159417162912017119294398916015625 : Int) * (6656439031598298037225 : Int) * (19797615340441493055364692556243594493307782417394514134743662524650970786395561225385702107225574608092734544886515289797792319351164739280094232881 : Int) = (86986478821957978761574764017518937072091107708401983032346716803699054506016132117171040857265381658032089934804247691054931640625 : Int) * 3806367660390735989470941844835999375138590274238103295970941617368042809043764649778448593328743489642861212169830837859849 * 5201183150660018903841769 := rfl
  have hBridge15 : (q11EdgeS004G006082P05LogP5 * (q11EdgeS004G006082P05LogY ^ 2)) = N3.frac (86986478821957978761574764017518937072091107708401983032346716803699054506016132117171040857265381658032089934804247691054931640625) (19797615340441493055364692556243594493307782417394514134743662524650970786395561225385702107225574608092734544886515289797792319351164739280094232881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19797615340441493055364692556243594493307782417394514134743662524650970786395561225385702107225574608092734544886515289797792319351164739280094232881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19797615340441493055364692556243594493307782417394514134743662524650970786395561225385702107225574608092734544886515289797792319351164739280094232881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86986478821957978761574764017518937072091107708401983032346716803699054506016132117171040857265381658032089934804247691054931640625 : Int) * 19797615340441493055364692556243594493307782417394514134743662524650970786395561225385702107225574608092734544886515289797792319351164739280094232881 = (86986478821957978761574764017518937072091107708401983032346716803699054506016132117171040857265381658032089934804247691054931640625 : Int) * 19797615340441493055364692556243594493307782417394514134743662524650970786395561225385702107225574608092734544886515289797792319351164739280094232881 := rfl
  have hBridge19 : (q11EdgeS004G006082P05LogP5 * (q11EdgeS004G006082P05LogY ^ 2)) = q11EdgeS004G006082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P05LogY ^ 2) 5 q11EdgeS004G006082P05LogP5 q11EdgeS004G006082P05LogP6 q11EdgeS004G006082P05LogP5_exact hBridge19
def q11EdgeS004G006082P05LogPositive : QI := ⟨((210206315885 : Rat) / 274877906944), ((420412631771 : Rat) / 549755813888)⟩
theorem q11EdgeS004G006082P05LogPositive_exact : logPos q11EdgeS004G006082P05LogArgument q11EdgeS004G006082P05LogK = q11EdgeS004G006082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082P05LogArgument q11EdgeS004G006082P05LogK q11EdgeS004G006082P05LogDown q11EdgeS004G006082P05LogUp q11EdgeS004G006082P05LogY q11EdgeS004G006082P05LogH0 q11EdgeS004G006082P05LogP6 q11EdgeS004G006082P05LogPositive
    q11EdgeS004G006082P05LogDown_exact q11EdgeS004G006082P05LogUp_exact q11EdgeS004G006082P05LogY_exact q11EdgeS004G006082P05LogH0_exact q11EdgeS004G006082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P05LogDown = N3.frac (1181098630611) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082P05LogUp = N3.frac (295274657653) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G006082P05LogY = N3.frac (81587002835) (2280610258387) := rfl
  have hBridge7 : q11EdgeS004G006082P05LogH0 = N3.frac (2638938938511715167186487878001047012308978436558880888687107912991437903849641697876715349051943578907677679042105597776490332) (2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357) := rfl
  have hBridge8 : q11EdgeS004G006082P05LogP6 = N3.frac (86986478821957978761574764017518937072091107708401983032346716803699054506016132117171040857265381658032089934804247691054931640625) (19797615340441493055364692556243594493307782417394514134743662524650970786395561225385702107225574608092734544886515289797792319351164739280094232881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1181098630611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1181098630610 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2280610258387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2280610258386 rfl
  have hInt15 : (0 : Int) * 2280610258387 ≤ (81587002835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81587002835 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G006082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81587002835 : Int) * (2638938938511715167186487878001047012308978436558880888687107912991437903849641697876715349051943578907677679042105597776490332 : Int) * (6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159 : Int) = (215303118657747196025956485476164556726220903599483282709742392725183377592107174618401788663588935334600745003274489490159886413234091220 : Int) * 2280610258387 * 2637812788650780040703362698471347566971043060047005584107862540836053666667328902296464875176819238322502820033692770636875357 := rfl
  have hBridge21 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogH0) = N3.frac (215303118657747196025956485476164556726220903599483282709742392725183377592107174618401788663588935334600745003274489490159886413234091220) (6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (215303118657747196025956485476164556726220903599483282709742392725183377592107174618401788663588935334600745003274489490159886413234091220 : Int) * (6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159 : Int) = (430606237315494392051912970952329113452441807198966565419484785450366755184214349236803577327177870669201490006548978980319772826468182440 : Int) * 1 * 6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogH0)) = N3.frac (430606237315494392051912970952329113452441807198966565419484785450366755184214349236803577327177870669201490006548978980319772826468182440) (6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19797615340441493055364692556243594493307782417394514134743662524650970786395561225385702107225574608092734544886515289797792319351164739280094232881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (45150644637010708447651337587211519567496312001252078364154067924354979242151969470616764426495128086656917591671036484657769326417623836238979196816445961422947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81587002835 : Int) * (86986478821957978761574764017518937072091107708401983032346716803699054506016132117171040857265381658032089934804247691054931640625 : Int) * (45150644637010708447651337587211519567496312001252078364154067924354979242151969470616764426495128086656917591671036484657769326417623836238979196816445961422947 : Int) = (7096966094253753073471470060961773508566883803983682942979693480566336898469157695599368262601611523681221122031849121540140911904403076171875 : Int) * 2280610258387 * 19797615340441493055364692556243594493307782417394514134743662524650970786395561225385702107225574608092734544886515289797792319351164739280094232881 := rfl
  have hBridge31 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogP6) = N3.frac (7096966094253753073471470060961773508566883803983682942979693480566336898469157695599368262601611523681221122031849121540140911904403076171875) (45150644637010708447651337587211519567496312001252078364154067924354979242151969470616764426495128086656917591671036484657769326417623836238979196816445961422947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2280610258387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (81587002835 : Int) * (81587002835 : Int) * (5201183150660018903841769 : Int) = (6656439031598298037225 : Int) * 2280610258387 * 2280610258387 := rfl
  have hBridge36 : (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) = N3.frac (6656439031598298037225) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G006082P05LogY ^ 2) = (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogY) := pow_two q11EdgeS004G006082P05LogY
  have hBridge38 : (q11EdgeS004G006082P05LogY ^ 2) = N3.frac (6656439031598298037225) (5201183150660018903841769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5201183150660018903841769 - (6656439031598298037225 : Int) * 1) * (5201183150660018903841769 : Int) = (5194526711628420605804544 : Int) * 1 * 5201183150660018903841769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G006082P05LogY ^ 2)) = N3.frac (5194526711628420605804544) (5201183150660018903841769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (45150644637010708447651337587211519567496312001252078364154067924354979242151969470616764426495128086656917591671036484657769326417623836238979196816445961422947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5201183150660018903841769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (45092861147262710580401066057342423842819177511123219970608218489869082685724409687971941639476895958376721642106902992525481813399157963303527966588700324790272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5194526711628420605804544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7096966094253753073471470060961773508566883803983682942979693480566336898469157695599368262601611523681221122031849121540140911904403076171875 : Int) * 5201183150660018903841769 * (45092861147262710580401066057342423842819177511123219970608218489869082685724409687971941639476895958376721642106902992525481813399157963303527966588700324790272 : Int) = (7096966094253753073471470060961773508566883803983682942979693480566336898469157695599368262601611523681221122031849121540140911904403076171875 : Int) * 45150644637010708447651337587211519567496312001252078364154067924354979242151969470616764426495128086656917591671036484657769326417623836238979196816445961422947 * (5194526711628420605804544 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogP6) / ((1 : Rat) - (q11EdgeS004G006082P05LogY ^ 2))) = N3.frac (7096966094253753073471470060961773508566883803983682942979693480566336898469157695599368262601611523681221122031849121540140911904403076171875) (45092861147262710580401066057342423842819177511123219970608218489869082685724409687971941639476895958376721642106902992525481813399157963303527966588700324790272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (45092861147262710580401066057342423842819177511123219970608218489869082685724409687971941639476895958376721642106902992525481813399157963303527966588700324790272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22546430573631355290200533028671211921409588755561609985304109244934541342862204843985970819738447979188360821053451496262740906699578981651763983294350162395136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7096966094253753073471470060961773508566883803983682942979693480566336898469157695599368262601611523681221122031849121540140911904403076171875 : Int) * (22546430573631355290200533028671211921409588755561609985304109244934541342862204843985970819738447979188360821053451496262740906699578981651763983294350162395136 : Int) = (7096966094253753073471470060961773508566883803983682942979693480566336898469157695599368262601611523681221122031849121540140911904403076171875 : Int) * 1 * 45092861147262710580401066057342423842819177511123219970608218489869082685724409687971941639476895958376721642106902992525481813399157963303527966588700324790272 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogP6) / ((1 : Rat) - (q11EdgeS004G006082P05LogY ^ 2)))) = N3.frac (7096966094253753073471470060961773508566883803983682942979693480566336898469157695599368262601611523681221122031849121540140911904403076171875) (22546430573631355290200533028671211921409588755561609985304109244934541342862204843985970819738447979188360821053451496262740906699578981651763983294350162395136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G006082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G006082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G006082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G006082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((295274657653 : Int) * 1099511627776 - (1181098630611 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G006082P05LogUp - q11EdgeS004G006082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1181098630611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1181098630611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1181098630611 : Int) = (1 : Int) * 1099511627776 * (1181098630611 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G006082P05LogUp - q11EdgeS004G006082P05LogDown) / q11EdgeS004G006082P05LogDown) = N3.frac (1) (1181098630611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (22546430573631355290200533028671211921409588755561609985304109244934541342862204843985970819738447979188360821053451496262740906699578981651763983294350162395136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (578691718056538119115147014402561105982846111392747989622805470619986561133463257662306584373286831465834594407038588404077016605289193862395275571221654168141824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((430606237315494392051912970952329113452441807198966565419484785450366755184214349236803577327177870669201490006548978980319772826468182440 : Int) * 22546430573631355290200533028671211921409588755561609985304109244934541342862204843985970819738447979188360821053451496262740906699578981651763983294350162395136 - (7096966094253753073471470060961773508566883803983682942979693480566336898469157695599368262601611523681221122031849121540140911904403076171875 : Int) * 6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159) * (578691718056538119115147014402561105982846111392747989622805470619986561133463257662306584373286831465834594407038588404077016605289193862395275571221654168141824 : Int) = (41422140776465599562314652702697525711711578668738770856564647246396662586126159992319378590520903908537601308515796526247687685947626583321850693918343148125715 : Int) * 6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159 * 22546430573631355290200533028671211921409588755561609985304109244934541342862204843985970819738447979188360821053451496262740906699578981651763983294350162395136 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogP6) / ((1 : Rat) - (q11EdgeS004G006082P05LogY ^ 2))))) = N3.frac (41422140776465599562314652702697525711711578668738770856564647246396662586126159992319378590520903908537601308515796526247687685947626583321850693918343148125715) (578691718056538119115147014402561105982846111392747989622805470619986561133463257662306584373286831465834594407038588404077016605289193862395275571221654168141824) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G006082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (578691718056538119115147014402561105982846111392747989622805470619986561133463257662306584373286831465834594407038588404077016605289193862395275571221654168141824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (275941714313763675267766482545166542998717361160634989558603987989419251028758648711350719629901328785817429736632627679861553480763050967404973779307200512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((41422140776465599562314652702697525711711578668738770856564647246396662586126159992319378590520903908537601308515796526247687685947626583321850693918343148125715 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 578691718056538119115147014402561105982846111392747989622805470619986561133463257662306584373286831465834594407038588404077016605289193862395275571221654168141824) * (275941714313763675267766482545166542998717361160634989558603987989419251028758648711350719629901328785817429736632627679861553480763050967404973779307200512000000000000000000000 : Int) = (211019837170002837426045639051932496229404603501034931207842371346692902297779320942315792984398744084850611039460492066910883081100853767805742558230849166009500841868906680879 : Int) * 578691718056538119115147014402561105982846111392747989622805470619986561133463257662306584373286831465834594407038588404077016605289193862395275571221654168141824 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogP6) / ((1 : Rat) - (q11EdgeS004G006082P05LogY ^ 2))))) + ((q11EdgeS004G006082P05LogK : Rat) * L2.lo)) = N3.frac (211019837170002837426045639051932496229404603501034931207842371346692902297779320942315792984398744084850611039460492066910883081100853767805742558230849166009500841868906680879) (275941714313763675267766482545166542998717361160634989558603987989419251028758648711350719629901328785817429736632627679861553480763050967404973779307200512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (22546430573631355290200533028671211921409588755561609985304109244934541342862204843985970819738447979188360821053451496262740906699578981651763983294350162395136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1736075154169614357345441043207683317948538334178243968868416411859959683400389772986919753119860494397503783221115765212231049815867581587185826713664962504425472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((430606237315494392051912970952329113452441807198966565419484785450366755184214349236803577327177870669201490006548978980319772826468182440 : Int) * 22546430573631355290200533028671211921409588755561609985304109244934541342862204843985970819738447979188360821053451496262740906699578981651763983294350162395136 + (7096966094253753073471470060961773508566883803983682942979693480566336898469157695599368262601611523681221122031849121540140911904403076171875 : Int) * 6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159) * (1736075154169614357345441043207683317948538334178243968868416411859959683400389772986919753119860494397503783221115765212231049815867581587185826713664962504425472 : Int) = (124266422329396799779876736623170550449741125394329432888994047552677160977251275984174018135812996847915516366195564225651115850747644467147252515033103174845895 : Int) * 6015822905501388489737598380980517544625914300120704561537864250134390691743575737037453836653675425423475688833576229687938234478082869159 * 22546430573631355290200533028671211921409588755561609985304109244934541342862204843985970819738447979188360821053451496262740906699578981651763983294350162395136 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogP6) / ((1 : Rat) - (q11EdgeS004G006082P05LogY ^ 2))))) = N3.frac (124266422329396799779876736623170550449741125394329432888994047552677160977251275984174018135812996847915516366195564225651115850747644467147252515033103174845895) (1736075154169614357345441043207683317948538334178243968868416411859959683400389772986919753119860494397503783221115765212231049815867581587185826713664962504425472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1736075154169614357345441043207683317948538334178243968868416411859959683400389772986919753119860494397503783221115765212231049815867581587185826713664962504425472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1181098630611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (578691718056538119115147014402561105982846111392747989622805470619986561133463257662306584373286831465834594407038588404077016605289193862395275571221654168141824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((124266422329396799779876736623170550449741125394329432888994047552677160977251275984174018135812996847915516366195564225651115850747644467147252515033103174845895 : Int) * 1181098630611 + (1 : Int) * 1736075154169614357345441043207683317948538334178243968868416411859959683400389772986919753119860494397503783221115765212231049815867581587185826713664962504425472) * (578691718056538119115147014402561105982846111392747989622805470619986561133463257662306584373286831465834594407038588404077016605289193862395275571221654168141824 : Int) = (41422140776955560462569280910225704747467844097697556574340089307613608139344779515927407645435501897439804646493375856606147377439404883471628205845466429997549 : Int) * 1736075154169614357345441043207683317948538334178243968868416411859959683400389772986919753119860494397503783221115765212231049815867581587185826713664962504425472 * 1181098630611 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogP6) / ((1 : Rat) - (q11EdgeS004G006082P05LogY ^ 2))))) + ((q11EdgeS004G006082P05LogUp - q11EdgeS004G006082P05LogDown) / q11EdgeS004G006082P05LogDown)) = N3.frac (41422140776955560462569280910225704747467844097697556574340089307613608139344779515927407645435501897439804646493375856606147377439404883471628205845466429997549) (578691718056538119115147014402561105982846111392747989622805470619986561133463257662306584373286831465834594407038588404077016605289193862395275571221654168141824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G006082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (578691718056538119115147014402561105982846111392747989622805470619986561133463257662306584373286831465834594407038588404077016605289193862395275571221654168141824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (275941714313763675267766482545166542998717361160634989558603987989419251028758648711350719629901328785817429736632627679861553480763050967404973779307200512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((41422140776955560462569280910225704747467844097697556574340089307613608139344779515927407645435501897439804646493375856606147377439404883471628205845466429997549 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 578691718056538119115147014402561105982846111392747989622805470619986561133463257662306584373286831465834594407038588404077016605289193862395275571221654168141824) * (275941714313763675267766482545166542998717361160634989558603987989419251028758648711350719629901328785817429736632627679861553480763050967404973779307200512000000000000000000000 : Int) = (211019837170236468989629642464934852355651729338056447446893373931441024295060121282123310806687286473082131655205495844331067352865044865329362462049176342930500977086202162641 : Int) * 578691718056538119115147014402561105982846111392747989622805470619986561133463257662306584373286831465834594407038588404077016605289193862395275571221654168141824 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogP6) / ((1 : Rat) - (q11EdgeS004G006082P05LogY ^ 2))))) + ((q11EdgeS004G006082P05LogUp - q11EdgeS004G006082P05LogDown) / q11EdgeS004G006082P05LogDown)) + ((q11EdgeS004G006082P05LogK : Rat) * L2.hi)) = N3.frac (211019837170236468989629642464934852355651729338056447446893373931441024295060121282123310806687286473082131655205495844331067352865044865329362462049176342930500977086202162641) (275941714313763675267766482545166542998717361160634989558603987989419251028758648711350719629901328785817429736632627679861553480763050967404973779307200512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (275941714313763675267766482545166542998717361160634989558603987989419251028758648711350719629901328785817429736632627679861553480763050967404973779307200512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (840825263540 : Int) * 275941714313763675267766482545166542998717361160634989558603987989419251028758648711350719629901328785817429736632627679861553480763050967404973779307200512000000000000000000000 ≤ (211019837170002837426045639051932496229404603501034931207842371346692902297779320942315792984398744084850611039460492066910883081100853767805742558230849166009500841868906680879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266556510551401859637983857576370830866510343612601020527737762011664917541813521128068040853018233155879040248830308254421298300695716068032764175815388444523958694710664495104 rfl
  have hInt114 : (211019837170002837426045639051932496229404603501034931207842371346692902297779320942315792984398744084850611039460492066910883081100853767805742558230849166009500841868906680879 : Int) * 1099511627776 < ((840825263540 : Int)+1) * 275941714313763675267766482545166542998717361160634989558603987989419251028758648711350719629901328785817429736632627679861553480763050967404973779307200512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9385203762361815629782624968795712132207017548033969030866225977754333486945127583282678776883095629938389487802319425440255180067334899372209603491812067476041305289335504895 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogP6) / ((1 : Rat) - (q11EdgeS004G006082P05LogY ^ 2))))) + ((q11EdgeS004G006082P05LogK : Rat) * L2.lo))) = N3.frac (840825263540) 1099511627776 := root129_rdn_cert (840825263540 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (275941714313763675267766482545166542998717361160634989558603987989419251028758648711350719629901328785817429736632627679861553480763050967404973779307200512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((840825263542 : Int)-1) * 275941714313763675267766482545166542998717361160634989558603987989419251028758648711350719629901328785817429736632627679861553480763050967404973779307200512000000000000000000000 < (211019837170236468989629642464934852355651729338056447446893373931441024295060121282123310806687286473082131655205495844331067352865044865329362462049176342930500977086202162641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247495417013737821515177562724427374972826785986551420410324782211490693886872723723323256061930682539552528762733283139878653686055948155829262474255786363208617315217405116415 rfl
  have hInt118 : (211019837170236468989629642464934852355651729338056447446893373931441024295060121282123310806687286473082131655205495844331067352865044865329362462049176342930500977086202162641 : Int) * 1099511627776 ≤ (840825263542 : Int) * 275941714313763675267766482545166542998717361160634989558603987989419251028758648711350719629901328785817429736632627679861553480763050967404973779307200512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28446297300025853752588919820739168025890575174083569148279205777928557141885924988027463567970646246264900973899344539982899794707102811575711305051414148791382684782594883584 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogP6) / ((1 : Rat) - (q11EdgeS004G006082P05LogY ^ 2))))) + ((q11EdgeS004G006082P05LogUp - q11EdgeS004G006082P05LogDown) / q11EdgeS004G006082P05LogDown)) + ((q11EdgeS004G006082P05LogK : Rat) * L2.hi))) = N3.frac (840825263542) 1099511627776 := root129_rup_cert (840825263542 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G006082P05LogPositive.lo = N3.frac (210206315885) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G006082P05LogPositive.hi = N3.frac (420412631771) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (840825263540 : Int) * 274877906944 = (210206315885 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogP6) / ((1 : Rat) - (q11EdgeS004G006082P05LogY ^ 2))))) + ((q11EdgeS004G006082P05LogK : Rat) * L2.lo))) = q11EdgeS004G006082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (840825263542 : Int) * 549755813888 = (420412631771 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P05LogY * q11EdgeS004G006082P05LogP6) / ((1 : Rat) - (q11EdgeS004G006082P05LogY ^ 2))))) + ((q11EdgeS004G006082P05LogUp - q11EdgeS004G006082P05LogDown) / q11EdgeS004G006082P05LogDown)) + ((q11EdgeS004G006082P05LogK : Rat) * L2.hi))) = q11EdgeS004G006082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G006082P05LogValue : QI := ⟨((210206315885 : Rat) / 274877906944), ((420412631771 : Rat) / 549755813888)⟩
theorem q11EdgeS004G006082P05LogValue_exact : logI q11EdgeS004G006082P05LogArgument = q11EdgeS004G006082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082P05LogArgument q11EdgeS004G006082P05LogK q11EdgeS004G006082P05LogPositive q11EdgeS004G006082P05LogValue q11EdgeS004G006082P05LogK_exact q11EdgeS004G006082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P05LogArgument = N3.frac (989844521430404395932491300552283946001449) (460734409809578017100914447678437006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (460734409809578017100914447678437006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 460734409809578017100914447678437006249999 rfl
  have hInt7 : (0 : Int) * 460734409809578017100914447678437006250000 < (989844521430404395932491300552283946001449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 989844521430404395932491300552283946001448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P05LogPositive.lo = N3.frac (210206315885) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G006082P05LogPositive.hi = N3.frac (420412631771) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G006082P05LogValue.lo = N3.frac (210206315885) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G006082P05LogValue.hi = N3.frac (420412631771) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (210206315885 : Int) * 274877906944 = (210206315885 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G006082P05LogPositive.lo = q11EdgeS004G006082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (420412631771 : Int) * 549755813888 = (420412631771 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G006082P05LogPositive.hi = q11EdgeS004G006082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082P05AtanMagnitude : Rat := ((901995693766809714893 : Rat) / 419819353837500000000)
def q11EdgeS004G006082P05AtanReduced : Rat := ((419819353837500000000 : Rat) / 901995693766809714893)
def q11EdgeS004G006082P05AtanRatio : Rat := ((-62356986091809714893 : Rat) / 2223810741371119429786)
def q11EdgeS004G006082P05AtanDown : Rat := ((-30830965067 : Rat) / 1099511627776)
def q11EdgeS004G006082P05AtanUp : Rat := ((-15415482533 : Rat) / 549755813888)
def q11EdgeS004G006082P05AtanIndex : Nat := 2
theorem q11EdgeS004G006082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082P05AtanArgument = q11EdgeS004G006082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082P05AtanArgument = N3.frac (901995693766809714893) (419819353837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (419819353837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419819353837499999999 rfl
  have hInt5 : (0 : Int) * 419819353837500000000 ≤ (901995693766809714893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 901995693766809714893 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082P05AtanMagnitude = N3.frac (901995693766809714893) (419819353837500000000) := rfl
  have hInt8 : (419819353837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (419819353837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (901995693766809714893 : Int) * 419819353837500000000 = (901995693766809714893 : Int) * 419819353837500000000 := rfl
  have hBridge11 : q11EdgeS004G006082P05AtanArgument = q11EdgeS004G006082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082P05AtanMagnitude = q11EdgeS004G006082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G006082P05AtanMagnitude = N3.frac (901995693766809714893) (419819353837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (419819353837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419819353837499999999 rfl
  have hInt5 : (1 : Int) * 419819353837500000000 < (901995693766809714893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482176339929309714892 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (419819353837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (901995693766809714893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (901995693766809714893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 419819353837500000000 * (901995693766809714893 : Int) = (419819353837500000000 : Int) * 1 * (901995693766809714893 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082P05AtanMagnitude) = N3.frac (419819353837500000000) (901995693766809714893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082P05AtanReduced = N3.frac (419819353837500000000) (901995693766809714893) := rfl
  have hInt14 : (901995693766809714893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (901995693766809714893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (419819353837500000000 : Int) * 901995693766809714893 = (419819353837500000000 : Int) * 901995693766809714893 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082P05AtanMagnitude) = q11EdgeS004G006082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082P05AtanIndex_exact : atIdx q11EdgeS004G006082P05AtanReduced = q11EdgeS004G006082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G006082P05AtanReduced = N3.frac (419819353837500000000) (901995693766809714893) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (901995693766809714893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901995693766809714892 rfl
  have hInt12 : (1 : Int) * 901995693766809714893 ≤ (419819353837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2456559136933190285107 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (901995693766809714893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901995693766809714892 rfl
  have hInt24 : (3 : Int) * 901995693766809714893 ≤ (419819353837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 652567749399570855321 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (901995693766809714893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901995693766809714892 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (419819353837500000000 : Int) * 8 < (5 : Int) * 901995693766809714893 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151423638134048574464 rfl
  have hBridge37 : q11EdgeS004G006082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G006082P05AtanIndex]
theorem q11EdgeS004G006082P05AtanRatio_exact : (q11EdgeS004G006082P05AtanReduced - (q11EdgeS004G006082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082P05AtanReduced * ((q11EdgeS004G006082P05AtanIndex : Rat) / 4)) = q11EdgeS004G006082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G006082P05AtanReduced = N3.frac (419819353837500000000) (901995693766809714893) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G006082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G006082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G006082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (901995693766809714893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1803991387533619429786 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((419819353837500000000 : Int) * 2 - (1 : Int) * 901995693766809714893) * (1803991387533619429786 : Int) = (-62356986091809714893 : Int) * 901995693766809714893 * 2 := rfl
  have hBridge16 : (q11EdgeS004G006082P05AtanReduced - ((q11EdgeS004G006082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-62356986091809714893) (1803991387533619429786) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (901995693766809714893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (901995693766809714893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (419819353837500000000 : Int) * (1 : Int) * (901995693766809714893 : Int) = (209909676918750000000 : Int) * 901995693766809714893 * 2 := rfl
  have hBridge22 : (q11EdgeS004G006082P05AtanReduced * ((q11EdgeS004G006082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (209909676918750000000) (901995693766809714893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (901995693766809714893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (901995693766809714893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 901995693766809714893 + (209909676918750000000 : Int) * 1) * (901995693766809714893 : Int) = (1111905370685559714893 : Int) * 1 * 901995693766809714893 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082P05AtanReduced * ((q11EdgeS004G006082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1111905370685559714893) (901995693766809714893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1803991387533619429786 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (901995693766809714893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2223810741371119429786 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1111905370685559714893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-62356986091809714893 : Int) * 901995693766809714893 * (2223810741371119429786 : Int) = (-62356986091809714893 : Int) * 1803991387533619429786 * (1111905370685559714893 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P05AtanReduced - ((q11EdgeS004G006082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P05AtanReduced * ((q11EdgeS004G006082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-62356986091809714893) (2223810741371119429786) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082P05AtanRatio = N3.frac (-62356986091809714893) (2223810741371119429786) := rfl
  have hInt35 : (2223810741371119429786 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2223810741371119429786 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-62356986091809714893 : Int) * 2223810741371119429786 = (-62356986091809714893 : Int) * 2223810741371119429786 := rfl
  have hBridge38 : ((q11EdgeS004G006082P05AtanReduced - ((q11EdgeS004G006082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P05AtanReduced * ((q11EdgeS004G006082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082P05AtanDown_exact : rdn q11EdgeS004G006082P05AtanRatio = q11EdgeS004G006082P05AtanDown := by
  have hBridge1 : q11EdgeS004G006082P05AtanRatio = N3.frac (-62356986091809714893) (2223810741371119429786) := rfl
  have hInt2 : 0 < (2223810741371119429786 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-30830965067 : Int) * 2223810741371119429786 ≤ (-62356986091809714893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1821262618764225617694 rfl
  have hInt4 : (-62356986091809714893 : Int) * 1099511627776 < ((-30830965067 : Int)+1) * 2223810741371119429786 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402548122606893812091 rfl
  have hBridge5 : (rdn q11EdgeS004G006082P05AtanRatio) = N3.frac (-30830965067) 1099511627776 := root129_rdn_cert (-30830965067 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-30830965067 : Int) * 1099511627776 = (-30830965067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082P05AtanRatio) = q11EdgeS004G006082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082P05AtanUp_exact : rup q11EdgeS004G006082P05AtanRatio = q11EdgeS004G006082P05AtanUp := by
  have hBridge1 : q11EdgeS004G006082P05AtanRatio = N3.frac (-62356986091809714893) (2223810741371119429786) := rfl
  have hInt2 : 0 < (2223810741371119429786 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-30830965066 : Int)-1) * 2223810741371119429786 < (-62356986091809714893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1821262618764225617693 rfl
  have hInt4 : (-62356986091809714893 : Int) * 1099511627776 ≤ (-30830965066 : Int) * 2223810741371119429786 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402548122606893812092 rfl
  have hBridge5 : (rup q11EdgeS004G006082P05AtanRatio) = N3.frac (-30830965066) 1099511627776 := root129_rup_cert (-30830965066 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P05AtanUp = N3.frac (-15415482533) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-30830965066 : Int) * 549755813888 = (-15415482533 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082P05AtanRatio) = q11EdgeS004G006082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082P05AtanH0 : Rat := ((1277878838362734613838209455878433749955741172643348897458954355292830911724358807809510827020021187941986389576437274295899 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G006082P05AtanH1 : Rat := ((352271686357496626490669150021952593359999270002441434535303097005532220215668518672918106548901389 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G006082P05AtanH2 : Rat := ((174819681182296538127272260969872796786780124017911851808056558902552029259 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G006082P05AtanH3 : Rat := ((144600235045500912596340654408024204934986684642319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G006082P05AtanH4 : Rat := ((13289629080098257752937535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G006082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P05AtanP1 : Rat := ((950548406962574314489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G006082P05AtanP2 : Rat := ((903542273979087797514672619981968275331121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G006082P05AtanP3 : Rat := ((858860669154163768248875479549934527956966904910925406062912169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G006082P05AtanP4 : Rat := ((816388640867300958024555015060878241626756694550842940904297968308574259482191116641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G006082P05AtanP5 : Rat := ((776016922038754119511962308511562812789888366991303672890601837922813133081848465952483546450396015311449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G006082P05AtanP6 : Rat := ((737641649019937955291346773168598162617028304612818158575596777775299331916012262115385121862838996594590974181289169008284561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G006082P05AtanH6_exact : hsum (-q11EdgeS004G006082P05AtanDown ^ 2) 6 0 = q11EdgeS004G006082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30830965067 : Int) * (-30830965067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05AtanDown ^ 2) = (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) := pow_two q11EdgeS004G006082P05AtanDown
  have hBridge8 : (q11EdgeS004G006082P05AtanDown ^ 2) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P05AtanDown ^ 2)) = N3.frac (-950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082P05AtanH5_exact : hsum (-q11EdgeS004G006082P05AtanDown ^ 2) 5 1 = q11EdgeS004G006082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30830965067 : Int) * (-30830965067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05AtanDown ^ 2) = (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) := pow_two q11EdgeS004G006082P05AtanDown
  have hBridge8 : (q11EdgeS004G006082P05AtanDown ^ 2) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P05AtanDown ^ 2)) = N3.frac (-950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-950548406962574314489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH6)) = q11EdgeS004G006082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P05AtanDown ^ 2) 5 0 q11EdgeS004G006082P05AtanH6 q11EdgeS004G006082P05AtanH5 q11EdgeS004G006082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e5bef8642c56dc92 : q11EdgeS004G006082P05AtanH4 = N3.frac (13289629080098257752937535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanH4_exact : hsum (-q11EdgeS004G006082P05AtanDown ^ 2) 4 2 = q11EdgeS004G006082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30830965067 : Int) * (-30830965067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05AtanDown ^ 2) = (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) := pow_two q11EdgeS004G006082P05AtanDown
  have hBridge8 : (q11EdgeS004G006082P05AtanDown ^ 2) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P05AtanDown ^ 2)) = N3.frac (-950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P05AtanH4 = N3.frac (13289629080098257752937535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5bef8642c56dc92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-950548406962574314489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-950548406962574314489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH5) = N3.frac (-950548406962574314489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-950548406962574314489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289629080098257752937535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH5)) = N3.frac (13289629080098257752937535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289629080098257752937535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289629080098257752937535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH5)) = q11EdgeS004G006082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P05AtanDown ^ 2) 4 1 q11EdgeS004G006082P05AtanH5 q11EdgeS004G006082P05AtanH4 q11EdgeS004G006082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c2eb68fe96e8712a : q11EdgeS004G006082P05AtanH3 = N3.frac (144600235045500912596340654408024204934986684642319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanH3_exact : hsum (-q11EdgeS004G006082P05AtanDown ^ 2) 3 3 = q11EdgeS004G006082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30830965067 : Int) * (-30830965067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05AtanDown ^ 2) = (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) := pow_two q11EdgeS004G006082P05AtanDown
  have hBridge8 : (q11EdgeS004G006082P05AtanDown ^ 2) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P05AtanDown ^ 2)) = N3.frac (-950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P05AtanH3 = N3.frac (144600235045500912596340654408024204934986684642319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2eb68fe96e8712a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P05AtanH4 = N3.frac (13289629080098257752937535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5bef8642c56dc92
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-950548406962574314489 : Int) * (13289629080098257752937535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-12632435751210900832020575841116287278662444615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH4) = N3.frac (-12632435751210900832020575841116287278662444615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-12632435751210900832020575841116287278662444615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144600235045500912596340654408024204934986684642319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH4)) = N3.frac (144600235045500912596340654408024204934986684642319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144600235045500912596340654408024204934986684642319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144600235045500912596340654408024204934986684642319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH4)) = q11EdgeS004G006082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P05AtanDown ^ 2) 3 2 q11EdgeS004G006082P05AtanH4 q11EdgeS004G006082P05AtanH3 q11EdgeS004G006082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1ddf406c94817545 : q11EdgeS004G006082P05AtanH2 = N3.frac (174819681182296538127272260969872796786780124017911851808056558902552029259) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanH2_exact : hsum (-q11EdgeS004G006082P05AtanDown ^ 2) 2 4 = q11EdgeS004G006082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30830965067 : Int) * (-30830965067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05AtanDown ^ 2) = (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) := pow_two q11EdgeS004G006082P05AtanDown
  have hBridge8 : (q11EdgeS004G006082P05AtanDown ^ 2) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P05AtanDown ^ 2)) = N3.frac (-950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P05AtanH2 = N3.frac (174819681182296538127272260969872796786780124017911851808056558902552029259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ddf406c94817545
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P05AtanH3 = N3.frac (144600235045500912596340654408024204934986684642319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2eb68fe96e8712a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-950548406962574314489 : Int) * (144600235045500912596340654408024204934986684642319 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-19635646152702100294838320735227256028156354554885009196491005083465713 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH3) = N3.frac (-19635646152702100294838320735227256028156354554885009196491005083465713) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-19635646152702100294838320735227256028156354554885009196491005083465713 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174819681182296538127272260969872796786780124017911851808056558902552029259 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH3)) = N3.frac (174819681182296538127272260969872796786780124017911851808056558902552029259) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174819681182296538127272260969872796786780124017911851808056558902552029259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174819681182296538127272260969872796786780124017911851808056558902552029259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH3)) = q11EdgeS004G006082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P05AtanDown ^ 2) 2 3 q11EdgeS004G006082P05AtanH3 q11EdgeS004G006082P05AtanH2 q11EdgeS004G006082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1ae80e96f3cecec6 : q11EdgeS004G006082P05AtanH1 = N3.frac (352271686357496626490669150021952593359999270002441434535303097005532220215668518672918106548901389) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanH1_exact : hsum (-q11EdgeS004G006082P05AtanDown ^ 2) 1 5 = q11EdgeS004G006082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30830965067 : Int) * (-30830965067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05AtanDown ^ 2) = (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) := pow_two q11EdgeS004G006082P05AtanDown
  have hBridge8 : (q11EdgeS004G006082P05AtanDown ^ 2) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P05AtanDown ^ 2)) = N3.frac (-950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P05AtanH1 = N3.frac (352271686357496626490669150021952593359999270002441434535303097005532220215668518672918106548901389) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ae80e96f3cecec6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P05AtanH2 = N3.frac (174819681182296538127272260969872796786780124017911851808056558902552029259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ddf406c94817545
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-950548406962574314489 : Int) * (174819681182296538127272260969872796786780124017911851808056558902552029259 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-166174569453537104509431496023505549446976186406272505958768285134034538137172080870637795633651 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH2) = N3.frac (-166174569453537104509431496023505549446976186406272505958768285134034538137172080870637795633651) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-166174569453537104509431496023505549446976186406272505958768285134034538137172080870637795633651 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352271686357496626490669150021952593359999270002441434535303097005532220215668518672918106548901389 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH2)) = N3.frac (352271686357496626490669150021952593359999270002441434535303097005532220215668518672918106548901389) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352271686357496626490669150021952593359999270002441434535303097005532220215668518672918106548901389 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352271686357496626490669150021952593359999270002441434535303097005532220215668518672918106548901389 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH2)) = q11EdgeS004G006082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P05AtanDown ^ 2) 1 4 q11EdgeS004G006082P05AtanH2 q11EdgeS004G006082P05AtanH1 q11EdgeS004G006082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a3085c35381c6f8b : q11EdgeS004G006082P05AtanH0 = N3.frac (1277878838362734613838209455878433749955741172643348897458954355292830911724358807809510827020021187941986389576437274295899) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanH0_exact : hsum (-q11EdgeS004G006082P05AtanDown ^ 2) 0 6 = q11EdgeS004G006082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30830965067 : Int) * (-30830965067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P05AtanDown ^ 2) = (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) := pow_two q11EdgeS004G006082P05AtanDown
  have hBridge8 : (q11EdgeS004G006082P05AtanDown ^ 2) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P05AtanDown ^ 2)) = N3.frac (-950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P05AtanH0 = N3.frac (1277878838362734613838209455878433749955741172643348897458954355292830911724358807809510827020021187941986389576437274295899) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3085c35381c6f8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P05AtanH1 = N3.frac (352271686357496626490669150021952593359999270002441434535303097005532220215668518672918106548901389) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ae80e96f3cecec6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-950548406962574314489 : Int) * (352271686357496626490669150021952593359999270002441434535303097005532220215668518672918106548901389 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-334851290285138041470534263057127837463194807116741392222026194789661173977583532163622853647038618785680550072734925221 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH1) = N3.frac (-334851290285138041470534263057127837463194807116741392222026194789661173977583532163622853647038618785680550072734925221) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-334851290285138041470534263057127837463194807116741392222026194789661173977583532163622853647038618785680550072734925221 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277878838362734613838209455878433749955741172643348897458954355292830911724358807809510827020021187941986389576437274295899 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH1)) = N3.frac (1277878838362734613838209455878433749955741172643348897458954355292830911724358807809510827020021187941986389576437274295899) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277878838362734613838209455878433749955741172643348897458954355292830911724358807809510827020021187941986389576437274295899 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277878838362734613838209455878433749955741172643348897458954355292830911724358807809510827020021187941986389576437274295899 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P05AtanDown ^ 2)) * q11EdgeS004G006082P05AtanH1)) = q11EdgeS004G006082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P05AtanDown ^ 2) 0 5 q11EdgeS004G006082P05AtanH1 q11EdgeS004G006082P05AtanH0 q11EdgeS004G006082P05AtanH1_exact hBridge33
theorem q11EdgeS004G006082P05AtanP0_exact : (q11EdgeS004G006082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G006082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3933173b5af4dd9e : q11EdgeS004G006082P05AtanP1 = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanP1_exact : (q11EdgeS004G006082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G006082P05AtanP1 = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3933173b5af4dd9e
  have hBridge2 : q11EdgeS004G006082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30830965067 : Int) * (-30830965067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P05AtanDown ^ 2) = (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) := pow_two q11EdgeS004G006082P05AtanDown
  have hBridge10 : (q11EdgeS004G006082P05AtanDown ^ 2) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (950548406962574314489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P05AtanP0 * (q11EdgeS004G006082P05AtanDown ^ 2)) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (950548406962574314489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (950548406962574314489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P05AtanP0 * (q11EdgeS004G006082P05AtanDown ^ 2)) = q11EdgeS004G006082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P05AtanDown ^ 2) 0 q11EdgeS004G006082P05AtanP0 q11EdgeS004G006082P05AtanP1 q11EdgeS004G006082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8071334af96273f4 : q11EdgeS004G006082P05AtanP2 = N3.frac (903542273979087797514672619981968275331121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanP2_exact : (q11EdgeS004G006082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G006082P05AtanP2 = N3.frac (903542273979087797514672619981968275331121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8071334af96273f4
  have hBridge2 : q11EdgeS004G006082P05AtanP1 = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3933173b5af4dd9e
  have hBridge3 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30830965067 : Int) * (-30830965067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P05AtanDown ^ 2) = (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) := pow_two q11EdgeS004G006082P05AtanDown
  have hBridge10 : (q11EdgeS004G006082P05AtanDown ^ 2) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (950548406962574314489 : Int) * (950548406962574314489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (903542273979087797514672619981968275331121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P05AtanP1 * (q11EdgeS004G006082P05AtanDown ^ 2)) = N3.frac (903542273979087797514672619981968275331121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (903542273979087797514672619981968275331121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (903542273979087797514672619981968275331121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P05AtanP1 * (q11EdgeS004G006082P05AtanDown ^ 2)) = q11EdgeS004G006082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P05AtanDown ^ 2) 1 q11EdgeS004G006082P05AtanP1 q11EdgeS004G006082P05AtanP2 q11EdgeS004G006082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2891854790550395 : q11EdgeS004G006082P05AtanP3 = N3.frac (858860669154163768248875479549934527956966904910925406062912169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanP3_exact : (q11EdgeS004G006082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G006082P05AtanP3 = N3.frac (858860669154163768248875479549934527956966904910925406062912169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2891854790550395
  have hBridge2 : q11EdgeS004G006082P05AtanP2 = N3.frac (903542273979087797514672619981968275331121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8071334af96273f4
  have hBridge3 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30830965067 : Int) * (-30830965067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P05AtanDown ^ 2) = (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) := pow_two q11EdgeS004G006082P05AtanDown
  have hBridge10 : (q11EdgeS004G006082P05AtanDown ^ 2) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (903542273979087797514672619981968275331121 : Int) * (950548406962574314489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (858860669154163768248875479549934527956966904910925406062912169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P05AtanP2 * (q11EdgeS004G006082P05AtanDown ^ 2)) = N3.frac (858860669154163768248875479549934527956966904910925406062912169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (858860669154163768248875479549934527956966904910925406062912169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (858860669154163768248875479549934527956966904910925406062912169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P05AtanP2 * (q11EdgeS004G006082P05AtanDown ^ 2)) = q11EdgeS004G006082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P05AtanDown ^ 2) 2 q11EdgeS004G006082P05AtanP2 q11EdgeS004G006082P05AtanP3 q11EdgeS004G006082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4ca72c4e7c6b9943 : q11EdgeS004G006082P05AtanP4 = N3.frac (816388640867300958024555015060878241626756694550842940904297968308574259482191116641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanP4_exact : (q11EdgeS004G006082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G006082P05AtanP4 = N3.frac (816388640867300958024555015060878241626756694550842940904297968308574259482191116641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ca72c4e7c6b9943
  have hBridge2 : q11EdgeS004G006082P05AtanP3 = N3.frac (858860669154163768248875479549934527956966904910925406062912169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2891854790550395
  have hBridge3 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30830965067 : Int) * (-30830965067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P05AtanDown ^ 2) = (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) := pow_two q11EdgeS004G006082P05AtanDown
  have hBridge10 : (q11EdgeS004G006082P05AtanDown ^ 2) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (858860669154163768248875479549934527956966904910925406062912169 : Int) * (950548406962574314489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (816388640867300958024555015060878241626756694550842940904297968308574259482191116641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P05AtanP3 * (q11EdgeS004G006082P05AtanDown ^ 2)) = N3.frac (816388640867300958024555015060878241626756694550842940904297968308574259482191116641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (816388640867300958024555015060878241626756694550842940904297968308574259482191116641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (816388640867300958024555015060878241626756694550842940904297968308574259482191116641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P05AtanP3 * (q11EdgeS004G006082P05AtanDown ^ 2)) = q11EdgeS004G006082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P05AtanDown ^ 2) 3 q11EdgeS004G006082P05AtanP3 q11EdgeS004G006082P05AtanP4 q11EdgeS004G006082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_10487547233d5b26 : q11EdgeS004G006082P05AtanP5 = N3.frac (776016922038754119511962308511562812789888366991303672890601837922813133081848465952483546450396015311449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanP5_exact : (q11EdgeS004G006082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G006082P05AtanP5 = N3.frac (776016922038754119511962308511562812789888366991303672890601837922813133081848465952483546450396015311449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10487547233d5b26
  have hBridge2 : q11EdgeS004G006082P05AtanP4 = N3.frac (816388640867300958024555015060878241626756694550842940904297968308574259482191116641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ca72c4e7c6b9943
  have hBridge3 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30830965067 : Int) * (-30830965067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P05AtanDown ^ 2) = (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) := pow_two q11EdgeS004G006082P05AtanDown
  have hBridge10 : (q11EdgeS004G006082P05AtanDown ^ 2) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (816388640867300958024555015060878241626756694550842940904297968308574259482191116641 : Int) * (950548406962574314489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (776016922038754119511962308511562812789888366991303672890601837922813133081848465952483546450396015311449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P05AtanP4 * (q11EdgeS004G006082P05AtanDown ^ 2)) = N3.frac (776016922038754119511962308511562812789888366991303672890601837922813133081848465952483546450396015311449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (776016922038754119511962308511562812789888366991303672890601837922813133081848465952483546450396015311449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (776016922038754119511962308511562812789888366991303672890601837922813133081848465952483546450396015311449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P05AtanP4 * (q11EdgeS004G006082P05AtanDown ^ 2)) = q11EdgeS004G006082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P05AtanDown ^ 2) 4 q11EdgeS004G006082P05AtanP4 q11EdgeS004G006082P05AtanP5 q11EdgeS004G006082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_acf51216b4d0517b : q11EdgeS004G006082P05AtanP6 = N3.frac (737641649019937955291346773168598162617028304612818158575596777775299331916012262115385121862838996594590974181289169008284561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanP6_exact : (q11EdgeS004G006082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G006082P05AtanP6 = N3.frac (737641649019937955291346773168598162617028304612818158575596777775299331916012262115385121862838996594590974181289169008284561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_acf51216b4d0517b
  have hBridge2 : q11EdgeS004G006082P05AtanP5 = N3.frac (776016922038754119511962308511562812789888366991303672890601837922813133081848465952483546450396015311449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10487547233d5b26
  have hBridge3 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30830965067 : Int) * (-30830965067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (950548406962574314489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P05AtanDown ^ 2) = (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanDown) := pow_two q11EdgeS004G006082P05AtanDown
  have hBridge10 : (q11EdgeS004G006082P05AtanDown ^ 2) = N3.frac (950548406962574314489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (776016922038754119511962308511562812789888366991303672890601837922813133081848465952483546450396015311449 : Int) * (950548406962574314489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (737641649019937955291346773168598162617028304612818158575596777775299331916012262115385121862838996594590974181289169008284561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P05AtanP5 * (q11EdgeS004G006082P05AtanDown ^ 2)) = N3.frac (737641649019937955291346773168598162617028304612818158575596777775299331916012262115385121862838996594590974181289169008284561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (737641649019937955291346773168598162617028304612818158575596777775299331916012262115385121862838996594590974181289169008284561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (737641649019937955291346773168598162617028304612818158575596777775299331916012262115385121862838996594590974181289169008284561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P05AtanP5 * (q11EdgeS004G006082P05AtanDown ^ 2)) = q11EdgeS004G006082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P05AtanDown ^ 2) 5 q11EdgeS004G006082P05AtanP5 q11EdgeS004G006082P05AtanP6 q11EdgeS004G006082P05AtanP5_exact hBridge19
def q11EdgeS004G006082P05AtanSeries : QI := ⟨((-619184110408083628672979845639120877172518415254529635551624445773556552659988536891225584088239706939605519281891202487001225581815706150858760505837291827669 : Rat) / (6435 * 2 ^ 520)), ((-619184110387995176729181653756411296931565419107802625879099431308498526333406453924995056801772235057481093094227036386476339340208041385589858859442748263979 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G006082P05AtanShifted : QI := ⟨((917589777081178993204840187063935733875884973907234600152965277280984203906027971930493689084448992548843449444158002754221051820178366636606823055399042279512723662462822459 : Rat) / (613689422607421875 * 2 ^ 520)), ((183517955416618955454892553677782336766153466910653985466938907784368935345286953660889692644752527205253399854184467603516869992398515017880815554889005535850149044169098433 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS004G006082P05AtanPositive : QI := ⟨((478235558253680956830049407118371904860401756344543916186997730120562983345704522127927620146672825694365938031468477951061107592165259136607863644499992868249420091035073343 : Rat) / (122737884521484375 * 2 ^ 520)), ((2391177791270320568230401751197741310723658580218297708388974958026818950509091896990442185362609812329590161506165321644301814008820928664308729464482335993134206551076853701 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G006082P05AtanValue : QI := ⟨((624072888613 : Rat) / 549755813888), ((312036444307 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_fbd94c0aa3043bd6 : q11EdgeS004G006082P05AtanSeries.lo = N3.frac (-619184110408083628672979845639120877172518415254529635551624445773556552659988536891225584088239706939605519281891202487001225581815706150858760505837291827669) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbc2702ea1b44f58 : q11EdgeS004G006082P05AtanSeries.hi = N3.frac (-619184110387995176729181653756411296931565419107802625879099431308498526333406453924995056801772235057481093094227036386476339340208041385589858859442748263979) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanSeries_exact : atser q11EdgeS004G006082P05AtanRatio = q11EdgeS004G006082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082P05AtanRatio q11EdgeS004G006082P05AtanDown q11EdgeS004G006082P05AtanUp q11EdgeS004G006082P05AtanH0 q11EdgeS004G006082P05AtanP6 q11EdgeS004G006082P05AtanSeries
    q11EdgeS004G006082P05AtanDown_exact q11EdgeS004G006082P05AtanUp_exact q11EdgeS004G006082P05AtanH0_exact q11EdgeS004G006082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P05AtanDown = N3.frac (-30830965067) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082P05AtanUp = N3.frac (-15415482533) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G006082P05AtanH0 = N3.frac (1277878838362734613838209455878433749955741172643348897458954355292830911724358807809510827020021187941986389576437274295899) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3085c35381c6f8b
  have hBridge7 : q11EdgeS004G006082P05AtanP6 = N3.frac (737641649019937955291346773168598162617028304612818158575596777775299331916012262115385121862838996594590974181289169008284561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_acf51216b4d0517b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-30830965067 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30830965066 rfl
  have hBridge11 : q11EdgeS004G006082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-30830965067 : Int) * (1277878838362734613838209455878433749955741172643348897458954355292830911724358807809510827020021187941986389576437274295899 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-39398237825420010353837570524017068743559268889860705907449986794380776394911467136548795098212552955039223999620590530133559090360233 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanH0) = N3.frac (-39398237825420010353837570524017068743559268889860705907449986794380776394911467136548795098212552955039223999620590530133559090360233) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G006082P05AtanDown) = N3.frac (30830965067) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30830965067) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30830965067 : Int) * (737641649019937955291346773168598162617028304612818158575596777775299331916012262115385121862838996594590974181289169008284561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22742203912897981886094920170944222853005984958868031607467490734268015677771012231223086215404727069453166286136825294719880333786430587 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G006082P05AtanDown) * q11EdgeS004G006082P05AtanP6) = N3.frac (22742203912897981886094920170944222853005984958868031607467490734268015677771012231223086215404727069453166286136825294719880333786430587) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (22742203912897981886094920170944222853005984958868031607467490734268015677771012231223086215404727069453166286136825294719880333786430587 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22742203912897981886094920170944222853005984958868031607467490734268015677771012231223086215404727069453166286136825294719880333786430587 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G006082P05AtanDown) * q11EdgeS004G006082P05AtanP6) / (13 : Rat)) = N3.frac (22742203912897981886094920170944222853005984958868031607467490734268015677771012231223086215404727069453166286136825294719880333786430587) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-39398237825420010353837570524017068743559268889860705907449986794380776394911467136548795098212552955039223999620590530133559090360233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22742203912897981886094920170944222853005984958868031607467490734268015677771012231223086215404727069453166286136825294719880333786430587 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-619184110408083628672979845639120877172518415254529635551624445773556552659988536891225584088239706939605519281891202487001225581815706150858760505837291827669 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanH0) - (((-q11EdgeS004G006082P05AtanDown) * q11EdgeS004G006082P05AtanP6) / (13 : Rat))) = N3.frac (-619184110408083628672979845639120877172518415254529635551624445773556552659988536891225584088239706939605519281891202487001225581815706150858760505837291827669) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-39398237825420010353837570524017068743559268889860705907449986794380776394911467136548795098212552955039223999620590530133559090360233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22742203912897981886094920170944222853005984958868031607467490734268015677771012231223086215404727069453166286136825294719880333786430587 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-619184110408083628650465063765351875105284444285294854927148520664277201368595721064300248567246404830694663928640522688242590958540249109086078975388725546539 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanH0) + (((-q11EdgeS004G006082P05AtanDown) * q11EdgeS004G006082P05AtanP6) / (13 : Rat))) = N3.frac (-619184110408083628650465063765351875105284444285294854927148520664277201368595721064300248567246404830694663928640522688242590958540249109086078975388725546539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-15415482533 : Int) * 1099511627776 - (-30830965067 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G006082P05AtanUp - q11EdgeS004G006082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-619184110408083628650465063765351875105284444285294854927148520664277201368595721064300248567246404830694663928640522688242590958540249109086078975388725546539 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-619184110387995176729181653756411296931565419107802625879099431308498526333406453924995056801772235057481093094227036386476339340208041385589858859442748263979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanH0) + (((-q11EdgeS004G006082P05AtanDown) * q11EdgeS004G006082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P05AtanUp - q11EdgeS004G006082P05AtanDown)) = N3.frac (-619184110387995176729181653756411296931565419107802625879099431308498526333406453924995056801772235057481093094227036386476339340208041385589858859442748263979) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G006082P05AtanSeries.lo = N3.frac (-619184110408083628672979845639120877172518415254529635551624445773556552659988536891225584088239706939605519281891202487001225581815706150858760505837291827669) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbd94c0aa3043bd6
  have hBridge53 : q11EdgeS004G006082P05AtanSeries.hi = N3.frac (-619184110387995176729181653756411296931565419107802625879099431308498526333406453924995056801772235057481093094227036386476339340208041385589858859442748263979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbc2702ea1b44f58
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-619184110408083628672979845639120877172518415254529635551624445773556552659988536891225584088239706939605519281891202487001225581815706150858760505837291827669 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-619184110408083628672979845639120877172518415254529635551624445773556552659988536891225584088239706939605519281891202487001225581815706150858760505837291827669 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanH0) - (((-q11EdgeS004G006082P05AtanDown) * q11EdgeS004G006082P05AtanP6) / (13 : Rat))) = q11EdgeS004G006082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-619184110387995176729181653756411296931565419107802625879099431308498526333406453924995056801772235057481093094227036386476339340208041385589858859442748263979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-619184110387995176729181653756411296931565419107802625879099431308498526333406453924995056801772235057481093094227036386476339340208041385589858859442748263979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G006082P05AtanDown * q11EdgeS004G006082P05AtanH0) + (((-q11EdgeS004G006082P05AtanDown) * q11EdgeS004G006082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P05AtanUp - q11EdgeS004G006082P05AtanDown)) = q11EdgeS004G006082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4d008834c5820b1a : q11EdgeS004G006082P05AtanShifted.lo = N3.frac (917589777081178993204840187063935733875884973907234600152965277280984203906027971930493689084448992548843449444158002754221051820178366636606823055399042279512723662462822459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f1a746a26fb0500 : q11EdgeS004G006082P05AtanShifted.hi = N3.frac (183517955416618955454892553677782336766153466910653985466938907784368935345286953660889692644752527205253399854184467603516869992398515017880815554889005535850149044169098433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanShifted_exact : atanS q11EdgeS004G006082P05AtanReduced = q11EdgeS004G006082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082P05AtanReduced q11EdgeS004G006082P05AtanRatio q11EdgeS004G006082P05AtanIndex q11EdgeS004G006082P05AtanSeries q11EdgeS004G006082P05AtanShifted
    q11EdgeS004G006082P05AtanIndex_exact q11EdgeS004G006082P05AtanRatio_exact q11EdgeS004G006082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082P05AtanSeries.lo = N3.frac (-619184110408083628672979845639120877172518415254529635551624445773556552659988536891225584088239706939605519281891202487001225581815706150858760505837291827669) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbd94c0aa3043bd6
  have hBridge9 : q11EdgeS004G006082P05AtanSeries.hi = N3.frac (-619184110387995176729181653756411296931565419107802625879099431308498526333406453924995056801772235057481093094227036386476339340208041385589858859442748263979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbc2702ea1b44f58
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-619184110408083628672979845639120877172518415254529635551624445773556552659988536891225584088239706939605519281891202487001225581815706150858760505837291827669 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (917589777081178993204840187063935733875884973907234600152965277280984203906027971930493689084448992548843449444158002754221051820178366636606823055399042279512723662462822459 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G006082P05AtanSeries.lo) = N3.frac (917589777081178993204840187063935733875884973907234600152965277280984203906027971930493689084448992548843449444158002754221051820178366636606823055399042279512723662462822459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-619184110387995176729181653756411296931565419107802625879099431308498526333406453924995056801772235057481093094227036386476339340208041385589858859442748263979 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (183517955416618955454892553677782336766153466910653985466938907784368935345286953660889692644752527205253399854184467603516869992398515017880815554889005535850149044169098433 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G006082P05AtanSeries.hi) = N3.frac (183517955416618955454892553677782336766153466910653985466938907784368935345286953660889692644752527205253399854184467603516869992398515017880815554889005535850149044169098433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082P05AtanShifted.lo = N3.frac (917589777081178993204840187063935733875884973907234600152965277280984203906027971930493689084448992548843449444158002754221051820178366636606823055399042279512723662462822459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d008834c5820b1a
  have hBridge21 : q11EdgeS004G006082P05AtanShifted.hi = N3.frac (183517955416618955454892553677782336766153466910653985466938907784368935345286953660889692644752527205253399854184467603516869992398515017880815554889005535850149044169098433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f1a746a26fb0500
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (917589777081178993204840187063935733875884973907234600152965277280984203906027971930493689084448992548843449444158002754221051820178366636606823055399042279512723662462822459 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (917589777081178993204840187063935733875884973907234600152965277280984203906027971930493689084448992548843449444158002754221051820178366636606823055399042279512723662462822459 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G006082P05AtanSeries.lo) = q11EdgeS004G006082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (183517955416618955454892553677782336766153466910653985466938907784368935345286953660889692644752527205253399854184467603516869992398515017880815554889005535850149044169098433 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (183517955416618955454892553677782336766153466910653985466938907784368935345286953660889692644752527205253399854184467603516869992398515017880815554889005535850149044169098433 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G006082P05AtanSeries.hi) = q11EdgeS004G006082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_90711001a364f416 : q11EdgeS004G006082P05AtanPositive.lo = N3.frac (478235558253680956830049407118371904860401756344543916186997730120562983345704522127927620146672825694365938031468477951061107592165259136607863644499992868249420091035073343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1d272c41424dac5 : q11EdgeS004G006082P05AtanPositive.hi = N3.frac (2391177791270320568230401751197741310723658580218297708388974958026818950509091896990442185362609812329590161506165321644301814008820928664308729464482335993134206551076853701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P05AtanPositive_exact : atanP q11EdgeS004G006082P05AtanMagnitude = q11EdgeS004G006082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082P05AtanMagnitude q11EdgeS004G006082P05AtanReduced q11EdgeS004G006082P05AtanShifted q11EdgeS004G006082P05AtanPositive
    q11EdgeS004G006082P05AtanReduced_exact q11EdgeS004G006082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P05AtanMagnitude = N3.frac (901995693766809714893) (419819353837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (419819353837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419819353837499999999 rfl
  have hInt7 : (1 : Int) * 419819353837500000000 < (901995693766809714893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482176339929309714892 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082P05AtanShifted.lo = N3.frac (917589777081178993204840187063935733875884973907234600152965277280984203906027971930493689084448992548843449444158002754221051820178366636606823055399042279512723662462822459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d008834c5820b1a
  have hBridge24 : q11EdgeS004G006082P05AtanShifted.hi = N3.frac (183517955416618955454892553677782336766153466910653985466938907784368935345286953660889692644752527205253399854184467603516869992398515017880815554889005535850149044169098433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f1a746a26fb0500
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (183517955416618955454892553677782336766153466910653985466938907784368935345286953660889692644752527205253399854184467603516869992398515017880815554889005535850149044169098433 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (478235558253680956830049407118371904860401756344543916186997730120562983345704522127927620146672825694365938031468477951061107592165259136607863644499992868249420091035073343 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P05AtanShifted.hi) = N3.frac (478235558253680956830049407118371904860401756344543916186997730120562983345704522127927620146672825694365938031468477951061107592165259136607863644499992868249420091035073343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (917589777081178993204840187063935733875884973907234600152965277280984203906027971930493689084448992548843449444158002754221051820178366636606823055399042279512723662462822459 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2391177791270320568230401751197741310723658580218297708388974958026818950509091896990442185362609812329590161506165321644301814008820928664308729464482335993134206551076853701 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P05AtanShifted.lo) = N3.frac (2391177791270320568230401751197741310723658580218297708388974958026818950509091896990442185362609812329590161506165321644301814008820928664308729464482335993134206551076853701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082P05AtanPositive.lo = N3.frac (478235558253680956830049407118371904860401756344543916186997730120562983345704522127927620146672825694365938031468477951061107592165259136607863644499992868249420091035073343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90711001a364f416
  have hBridge46 : q11EdgeS004G006082P05AtanPositive.hi = N3.frac (2391177791270320568230401751197741310723658580218297708388974958026818950509091896990442185362609812329590161506165321644301814008820928664308729464482335993134206551076853701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1d272c41424dac5
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (478235558253680956830049407118371904860401756344543916186997730120562983345704522127927620146672825694365938031468477951061107592165259136607863644499992868249420091035073343 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (478235558253680956830049407118371904860401756344543916186997730120562983345704522127927620146672825694365938031468477951061107592165259136607863644499992868249420091035073343 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P05AtanShifted.hi) = q11EdgeS004G006082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2391177791270320568230401751197741310723658580218297708388974958026818950509091896990442185362609812329590161506165321644301814008820928664308729464482335993134206551076853701 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2391177791270320568230401751197741310723658580218297708388974958026818950509091896990442185362609812329590161506165321644301814008820928664308729464482335993134206551076853701 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P05AtanShifted.lo) = q11EdgeS004G006082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082P05AtanValue_exact : atanI q11EdgeS004G006082P05AtanArgument = q11EdgeS004G006082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082P05AtanArgument q11EdgeS004G006082P05AtanMagnitude q11EdgeS004G006082P05AtanPositive q11EdgeS004G006082P05AtanValue
    q11EdgeS004G006082P05AtanMagnitude_exact q11EdgeS004G006082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P05AtanArgument = N3.frac (901995693766809714893) (419819353837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (419819353837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419819353837499999999 rfl
  have hInt7 : (0 : Int) * 419819353837500000000 ≤ (901995693766809714893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 901995693766809714893 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P05AtanPositive.lo = N3.frac (478235558253680956830049407118371904860401756344543916186997730120562983345704522127927620146672825694365938031468477951061107592165259136607863644499992868249420091035073343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90711001a364f416
  have hBridge10 : q11EdgeS004G006082P05AtanPositive.hi = N3.frac (2391177791270320568230401751197741310723658580218297708388974958026818950509091896990442185362609812329590161506165321644301814008820928664308729464482335993134206551076853701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1d272c41424dac5
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1248145777226 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (478235558253680956830049407118371904860401756344543916186997730120562983345704522127927620146672825694365938031468477951061107592165259136607863644499992868249420091035073343 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 276266062656911230974874845255948593463387016710714435036655022429502124976166501218290897098043480130968020543788890276635439914155190533920886354140380662011596069475975168 rfl
  have hInt13 : (478235558253680956830049407118371904860401756344543916186997730120562983345704522127927620146672825694365938031468477951061107592165259136607863644499992868249420091035073343 : Int) * 1099511627776 < ((1248145777226 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 145019308579322227695822668725763417426894814615028003369844576644470294621115113995185963784300384894351095703428090862250821003300259552042495146612310537988403930524024831 rfl
  have hBridge14 : (rdn q11EdgeS004G006082P05AtanPositive.lo) = N3.frac (1248145777226) 1099511627776 := root129_rdn_cert (1248145777226 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1248145777228 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2391177791270320568230401751197741310723658580218297708388974958026818950509091896990442185362609812329590161506165321644301814008820928664308729464482335993134206551076853701 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1381330329541647075266319724670127144161028782039339398933005714441475762417682487195653494547001178181556664349933566021565104730724775708978808330328493000714298463119998975 rfl
  have hInt17 : (2391177791270320568230401751197741310723658580218297708388974958026818950509091896990442185362609812329590161506165321644301814008820928664308729464482335993134206551076853701 : Int) * 1099511627776 ≤ (1248145777228 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 725096526639520218087167845238432910290380374589372793099492280928386335568725588871730809864718146945038916886151339672866199856552474720838099173434962999285701536880001024 rfl
  have hBridge18 : (rup q11EdgeS004G006082P05AtanPositive.hi) = N3.frac (1248145777228) 1099511627776 := root129_rup_cert (1248145777228 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082P05AtanValue.lo = N3.frac (624072888613) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G006082P05AtanValue.hi = N3.frac (312036444307) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1248145777226 : Int) * 549755813888 = (624072888613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082P05AtanPositive.lo) = q11EdgeS004G006082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1248145777228 : Int) * 274877906944 = (312036444307 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082P05AtanPositive.hi) = q11EdgeS004G006082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082P05 : EV := ⟨⟨((-130453716137 : Rat) / 1099511627776), ((-65226858067 : Rat) / 549755813888)⟩, ⟨((210206315885 : Rat) / 549755813888), ((420412631771 : Rat) / 1099511627776)⟩, ⟨((624072888613 : Rat) / 549755813888), ((312036444307 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G006082P05AtU_exact : edge q11EdgeS004G006082P05U q11EdgeS004G006082Y = q11EdgeS004G006082P05 := by
  refine q11Edge082_exact q11EdgeS004G006082P05U q11EdgeS004G006082Y q11EdgeS004G006082P05LogArgument q11EdgeS004G006082P05AtanArgument q11EdgeS004G006082P05LogValue q11EdgeS004G006082P05AtanValue q11EdgeS004G006082P05
    q11EdgeS004G006082P05LogArgument_exact q11EdgeS004G006082P05AtanArgument_exact q11EdgeS004G006082P05LogValue_exact q11EdgeS004G006082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P05U = N3.frac (901995693766809714893) (678774196481847722500) := rfl
  have hBridge5 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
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
  have hInt17 : 0 < (678774196481847722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 678774196481847722499 rfl
  have hInt18 : (0 : Int) * 678774196481847722500 ≤ (901995693766809714893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 901995693766809714893 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082P05LogValue.lo = N3.frac (210206315885) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G006082P05LogValue.hi = N3.frac (420412631771) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (210206315885 : Int) * (549755813888 : Int) = (210206315885 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.lo) = N3.frac (210206315885) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (420412631771 : Int) * (1099511627776 : Int) = (420412631771 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.hi) = N3.frac (420412631771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082P05AtanValue.lo = N3.frac (624072888613) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G006082P05AtanValue.hi = N3.frac (312036444307) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((210206315885 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-339549498003 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.lo) - (1 : Rat)) = N3.frac (-339549498003) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (373160060833051420901066670080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (901995693766809714893 : Int) * (-339549498003 : Int) * (373160060833051420901066670080000 : Int) = (-306272185019387954834741702858679 : Int) * 678774196481847722500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.lo) - (1 : Rat))) = N3.frac (-306272185019387954834741702858679) (373160060833051420901066670080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (624072888613 : Int) * (2332250380206571380631666688 : Int) = (1637486730281323572514921875 : Int) * 271509678592739089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082P05AtanValue.lo) = N3.frac (1637486730281323572514921875) (2332250380206571380631666688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (373160060833051420901066670080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3847010936423210524753264640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-306272185019387954834741702858679 : Int) * 2332250380206571380631666688 + (1637486730281323572514921875 : Int) * 373160060833051420901066670080000) * (3847010936423210524753264640000 : Int) = (-456436166746146218890249514007 : Int) * 373160060833051420901066670080000 * 2332250380206571380631666688 := rfl
  have hBridge57 : ((q11EdgeS004G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P05AtanValue.lo)) = N3.frac (-456436166746146218890249514007) (3847010936423210524753264640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((420412631771 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-679098996005 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.hi) - (1 : Rat)) = N3.frac (-679098996005) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (149264024333220568360426668032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (901995693766809714893 : Int) * (-679098996005 : Int) * (149264024333220568360426668032000 : Int) = (-122508874007574782795143319200493 : Int) * 678774196481847722500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.hi) - (1 : Rat))) = N3.frac (-122508874007574782795143319200493) (149264024333220568360426668032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1166125190103285690315833344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (312036444307 : Int) * (1166125190103285690315833344 : Int) = (818743365141973721738203125 : Int) * 271509678592739089 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082P05AtanValue.hi) = N3.frac (818743365141973721738203125) (1166125190103285690315833344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (149264024333220568360426668032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1166125190103285690315833344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (149264024333220568360426668032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-122508874007574782795143319200493 : Int) * 1166125190103285690315833344 + (818743365141973721738203125 : Int) * 149264024333220568360426668032000) * (149264024333220568360426668032000 : Int) = (-17709723269402146412653319200493 : Int) * 149264024333220568360426668032000 * 1166125190103285690315833344 := rfl
  have hBridge77 : ((q11EdgeS004G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P05AtanValue.hi)) = N3.frac (-17709723269402146412653319200493) (149264024333220568360426668032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3847010936423210524753264640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-130453716137 : Int) * 3847010936423210524753264640000 ≤ (-456436166746146218890249514007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1195069387427353869970013421568 rfl
  have hInt80 : (-456436166746146218890249514007 : Int) * 1099511627776 < ((-130453716137 : Int)+1) * 3847010936423210524753264640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2651941548995856654783251218431 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P05AtanValue.lo))) = N3.frac (-130453716137) 1099511627776 := root129_rdn_cert (-130453716137 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (149264024333220568360426668032000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-130453716134 : Int)-1) * 149264024333220568360426668032000 < (-17709723269402146412653319200493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130830098709732921627033764626431 rfl
  have hInt84 : (-17709723269402146412653319200493 : Int) * 1099511627776 ≤ (-130453716134 : Int) * 149264024333220568360426668032000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18433925623487646733392903405568 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P05AtanValue.hi))) = N3.frac (-130453716134) 1099511627776 := root129_rup_cert (-130453716134 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082P05.g.lo = N3.frac (-130453716137) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-130453716137 : Int) * 1099511627776 = (-130453716137 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P05AtanValue.lo))) = q11EdgeS004G006082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082P05.g.hi = N3.frac (-65226858067) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-130453716134 : Int) * 549755813888 = (-65226858067 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P05AtanValue.hi))) = q11EdgeS004G006082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082P05.l.lo = N3.frac (210206315885) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (210206315885 : Int) * 549755813888 = (210206315885 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.lo) = q11EdgeS004G006082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082P05.l.hi = N3.frac (420412631771) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (420412631771 : Int) * 1099511627776 = (420412631771 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P05LogValue.hi) = q11EdgeS004G006082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082P05.a.lo = N3.frac (624072888613) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (624072888613 : Int) * 549755813888 = (624072888613 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G006082P05AtanValue.lo = q11EdgeS004G006082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082P05.a.hi = N3.frac (312036444307) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (312036444307 : Int) * 274877906944 = (312036444307 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G006082P05AtanValue.hi = q11EdgeS004G006082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082P05_exact : edge (q11EdgeS004G006082X - pinnedEdge 5) q11EdgeS004G006082Y = q11EdgeS004G006082P05 := by
  rw [q11EdgeS004G006082P05U_exact]
  exact q11EdgeS004G006082P05AtU_exact

end Li2Lean.P0.Q11Data
end
