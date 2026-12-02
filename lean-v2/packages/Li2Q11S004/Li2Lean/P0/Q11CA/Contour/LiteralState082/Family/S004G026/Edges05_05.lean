/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G026.Coordinates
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
def q11EdgeS004G026082P05U : Rat := ((3308035519855514752453 : Rat) / 3007671166742572422500)
def q11EdgeS004G026082P05LogArgument : Rat := ((17598794914412555840098563247878717869517209 : Rat) / 9046085847254626884191453072657518506250000)
def q11EdgeS004G026082P05AtanArgument : Rat := ((3308035519855514752453 : Rat) / 2579863545575000000000)
theorem q11EdgeS004G026082P05U_exact : q11EdgeS004G026082X - pinnedEdge 5 = q11EdgeS004G026082P05U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 32 - (28 : Int) * 6015342333485144845000) * (3007671166742572422500 : Int) = (3308035519855514752453 : Int) * 6015342333485144845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G026082X - pinnedEdge 5) = N3.frac (3308035519855514752453) (3007671166742572422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082P05U = N3.frac (3308035519855514752453) (3007671166742572422500) := rfl
  have hInt9 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3308035519855514752453 : Int) * 3007671166742572422500 = (3308035519855514752453 : Int) * 3007671166742572422500 := rfl
  have hBridge12 : (q11EdgeS004G026082X - pinnedEdge 5) = q11EdgeS004G026082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082P05LogArgument_exact : q11EdgeS004G026082P05U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082P05LogArgument := by
  have hBridge1 : q11EdgeS004G026082P05U = N3.frac (3308035519855514752453) (3007671166742572422500) := rfl
  have hInt2 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3308035519855514752453 : Int) * (3308035519855514752453 : Int) * (9046085847254626884191453072657518506250000 : Int) = (10943099000625745738017938247878717869517209 : Int) * 3007671166742572422500 * 3007671166742572422500 := rfl
  have hBridge6 : (q11EdgeS004G026082P05U * q11EdgeS004G026082P05U) = N3.frac (10943099000625745738017938247878717869517209) (9046085847254626884191453072657518506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05U ^ 2) = (q11EdgeS004G026082P05U * q11EdgeS004G026082P05U) := pow_two q11EdgeS004G026082P05U
  have hBridge8 : (q11EdgeS004G026082P05U ^ 2) = N3.frac (10943099000625745738017938247878717869517209) (9046085847254626884191453072657518506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt10 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1031945418230000000 : Int) * (1031945418230000000 : Int) * (1447373735560740301470632491625202961 : Int) = (1064911346205889616332900000000000000 : Int) * 1203068466697028969 * 1203068466697028969 := rfl
  have hBridge14 : (q11EdgeS004G026082Y * q11EdgeS004G026082Y) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G026082Y ^ 2) = (q11EdgeS004G026082Y * q11EdgeS004G026082Y) := pow_two q11EdgeS004G026082Y
  have hBridge16 : (q11EdgeS004G026082Y ^ 2) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := hBridge15.trans hBridge14
  have hInt17 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((10943099000625745738017938247878717869517209 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 9046085847254626884191453072657518506250000) * (9046085847254626884191453072657518506250000 : Int) = (17598794914412555840098563247878717869517209 : Int) * 9046085847254626884191453072657518506250000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082P05U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (17598794914412555840098563247878717869517209) (9046085847254626884191453072657518506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082P05LogArgument = N3.frac (17598794914412555840098563247878717869517209) (9046085847254626884191453072657518506250000) := rfl
  have hInt23 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17598794914412555840098563247878717869517209 : Int) * 9046085847254626884191453072657518506250000 = (17598794914412555840098563247878717869517209 : Int) * 9046085847254626884191453072657518506250000 := rfl
  have hBridge26 : ((q11EdgeS004G026082P05U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082P05AtanArgument_exact : q11EdgeS004G026082P05U / q11EdgeS004G026082Y = q11EdgeS004G026082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G026082P05U = N3.frac (3308035519855514752453) (3007671166742572422500) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3308035519855514752453 : Int) * 1203068466697028969 * (2579863545575000000000 : Int) = (3308035519855514752453 : Int) * 3007671166742572422500 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082P05U / q11EdgeS004G026082Y) = N3.frac (3308035519855514752453) (2579863545575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082P05AtanArgument = N3.frac (3308035519855514752453) (2579863545575000000000) := rfl
  have hInt10 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3308035519855514752453 : Int) * 2579863545575000000000 = (3308035519855514752453 : Int) * 2579863545575000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082P05U / q11EdgeS004G026082Y) = q11EdgeS004G026082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082P05LogK : Int := 1
def q11EdgeS004G026082P05LogDown : Rat := ((1069527747689 : Rat) / 1099511627776)
def q11EdgeS004G026082P05LogUp : Rat := ((534763873845 : Rat) / 549755813888)
def q11EdgeS004G026082P05LogY : Rat := ((-29983880087 : Rat) / 2169039375465)
theorem q11EdgeS004G026082P05LogK_exact : logRed q11EdgeS004G026082P05LogArgument = q11EdgeS004G026082P05LogK := by
  have hBridge1 : q11EdgeS004G026082P05LogArgument = N3.frac (17598794914412555840098563247878717869517209) (9046085847254626884191453072657518506250000) := rfl
  have hInt2 : (9046085847254626884191453072657518506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2196537531488236771187859744082252561722311 : Int) * 17598794914412555840098563247878717869517209 + (4273275114916494534834119961063625156949375 : Int) * 9046085847254626884191453072657518506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082P05LogArgument.num = (17598794914412555840098563247878717869517209 : Int) ∧ q11EdgeS004G026082P05LogArgument.den = (9046085847254626884191453072657518506250000 : Nat) := N3.canonical hInt2 (-2196537531488236771187859744082252561722311) (4273275114916494534834119961063625156949375) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 17598794914412555840098563247878717869517209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (17598794914412555840098563247878717869517209 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 17598794914412555840098563247878717869517209 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 9046085847254626884191453072657518506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (9046085847254626884191453072657518506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 9046085847254626884191453072657518506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18092171694509253768382906145315037012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17598794914412555840098563247878717869517209 : Int) * 1 * (18092171694509253768382906145315037012500000 : Int) = (17598794914412555840098563247878717869517209 : Int) * 9046085847254626884191453072657518506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082P05LogArgument / pow2z (1 : Int)) = N3.frac (17598794914412555840098563247878717869517209) (18092171694509253768382906145315037012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (18092171694509253768382906145315037012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18092171694509253768382906145315037012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (17598794914412555840098563247878717869517209 : Int) * 3 ≤ (4 : Int) * 18092171694509253768382906145315037012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19572302034799347553235934837623994441448373 rfl
  have hBridge42 : (q11EdgeS004G026082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (18092171694509253768382906145315037012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18092171694509253768382906145315037012499999 rfl
  have hInt45 : (2 : Int) * 18092171694509253768382906145315037012500000 ≤ (17598794914412555840098563247878717869517209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16612041354219159983529877453006079583551627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G026082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G026082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17598794914412555840098563247878717869517209 : Int) - (Nat.log2 9046085847254626884191453072657518506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G026082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G026082P05LogDown_exact : rdn (q11EdgeS004G026082P05LogArgument / pow2z q11EdgeS004G026082P05LogK) = q11EdgeS004G026082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G026082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P05LogArgument = N3.frac (17598794914412555840098563247878717869517209) (9046085847254626884191453072657518506250000) := rfl
  have hInt10 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18092171694509253768382906145315037012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17598794914412555840098563247878717869517209 : Int) * 1 * (18092171694509253768382906145315037012500000 : Int) = (17598794914412555840098563247878717869517209 : Int) * 9046085847254626884191453072657518506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P05LogArgument / pow2z q11EdgeS004G026082P05LogK) = N3.frac (17598794914412555840098563247878717869517209) (18092171694509253768382906145315037012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (18092171694509253768382906145315037012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1069527747689 : Int) * 18092171694509253768382906145315037012500000 ≤ (17598794914412555840098563247878717869517209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10579123492561159626949988417928899721897184 rfl
  have hInt18 : (17598794914412555840098563247878717869517209 : Int) * 1099511627776 < ((1069527747689 : Int)+1) * 18092171694509253768382906145315037012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7513048201948094141432917727386137290602815 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082P05LogArgument / pow2z q11EdgeS004G026082P05LogK)) = N3.frac (1069527747689) 1099511627776 := root129_rdn_cert (1069527747689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P05LogDown = N3.frac (1069527747689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1069527747689 : Int) * 1099511627776 = (1069527747689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082P05LogArgument / pow2z q11EdgeS004G026082P05LogK)) = q11EdgeS004G026082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P05LogUp_exact : rup (q11EdgeS004G026082P05LogArgument / pow2z q11EdgeS004G026082P05LogK) = q11EdgeS004G026082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G026082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P05LogArgument = N3.frac (17598794914412555840098563247878717869517209) (9046085847254626884191453072657518506250000) := rfl
  have hInt10 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18092171694509253768382906145315037012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17598794914412555840098563247878717869517209 : Int) * 1 * (18092171694509253768382906145315037012500000 : Int) = (17598794914412555840098563247878717869517209 : Int) * 9046085847254626884191453072657518506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P05LogArgument / pow2z q11EdgeS004G026082P05LogK) = N3.frac (17598794914412555840098563247878717869517209) (18092171694509253768382906145315037012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (18092171694509253768382906145315037012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1069527747690 : Int)-1) * 18092171694509253768382906145315037012500000 < (17598794914412555840098563247878717869517209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10579123492561159626949988417928899721897183 rfl
  have hInt18 : (17598794914412555840098563247878717869517209 : Int) * 1099511627776 ≤ (1069527747690 : Int) * 18092171694509253768382906145315037012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7513048201948094141432917727386137290602816 rfl
  have hBridge19 : (rup (q11EdgeS004G026082P05LogArgument / pow2z q11EdgeS004G026082P05LogK)) = N3.frac (1069527747690) 1099511627776 := root129_rup_cert (1069527747690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P05LogUp = N3.frac (534763873845) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1069527747690 : Int) * 549755813888 = (534763873845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082P05LogArgument / pow2z q11EdgeS004G026082P05LogK)) = q11EdgeS004G026082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P05LogY_exact : logCoordinate q11EdgeS004G026082P05LogDown = q11EdgeS004G026082P05LogY := by
  have hBridge1 : q11EdgeS004G026082P05LogDown = N3.frac (1069527747689) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1069527747689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-29983880087 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082P05LogDown - (1 : Rat)) = N3.frac (-29983880087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1069527747689 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2169039375465 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082P05LogDown + (1 : Rat)) = N3.frac (2169039375465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-29983880087 : Int) * 1099511627776 * (2169039375465 : Int) = (-29983880087 : Int) * 1099511627776 * (2169039375465 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082P05LogDown - (1 : Rat)) / (q11EdgeS004G026082P05LogDown + (1 : Rat))) = N3.frac (-29983880087) (2169039375465) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082P05LogDown = ((q11EdgeS004G026082P05LogDown - (1 : Rat)) / (q11EdgeS004G026082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082P05LogDown = N3.frac (-29983880087) (2169039375465) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt23 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-29983880087 : Int) * 2169039375465 = (-29983880087 : Int) * 2169039375465 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082P05LogDown = q11EdgeS004G026082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082P05LogH0 : Rat := ((8452271837296772948350454030072213165092108392117107567138588924781229865009316613213973610257499375930604217729584993513708 : Rat) / 8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625)
def q11EdgeS004G026082P05LogH1 : Rat := ((598879519999138682983765190233560778534151536569132134829056106206412557468669674542680435642997907 : Rat) / 1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625)
def q11EdgeS004G026082P05LogH2 : Rat := ((76377480047423359238682748172039327253887003175530080335004215052292568928 : Rat) / 381835274362324859186771599818915371865676901446521726522454629446708015625)
def q11EdgeS004G026082P05LogH3 : Rat := ((81171902952090306658658949983486032962345974012509 : Rat) / 568118869929719391829282034541174773949002812599375)
def q11EdgeS004G026082P05LogH4 : Rat := ((1917042267891822742213948 : Rat) / 17250683311831189894542825)
def q11EdgeS004G026082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P05LogP1 : Rat := ((899033065071595127569 : Rat) / 4704731812317597243966225)
def q11EdgeS004G026082P05LogP2 : Rat := ((808260452092026998959974000261621383849761 : Rat) / 22134501425833223058283715631474341842168940750625)
def q11EdgeS004G026082P05LogP3 : Rat := ((726652871620448205114243523693847843465646153698966955125161009 : Rat) / 104136893007906779778210436314249646872457336758142289051578535303647640625)
def q11EdgeS004G026082P05LogP4 : Rat := ((653284958416007871559653199256991491652353194218841828442982680915463985801019757121 : Rat) / 489936153370212984567541784063182856889050487146980865162309482873062595336459191279721738437890625)
def q11EdgeS004G026082P05LogP5 : Rat := ((587324778529913121769104289801090321213340288521103475314441511376155150734807538138297420026367391168849 : Rat) / 2305018206765354413740172256132877863698500454813772843587710832955062575861415279987808856048106757643352825957697744140625)
def q11EdgeS004G026082P05LogP6 : Rat := ((528024395834243580491079854200068524413438045659672259415369860399523815475616015959172893189571693049835597706580468173898081 : Rat) / 10844492485340223959538645042341777179761924855807189074503987303564865722129161087659600477588753610254939384155559929843407261489858407129150390625)
theorem q11EdgeS004G026082P05LogH6_exact : hsum (q11EdgeS004G026082P05LogY ^ 2) 6 0 = q11EdgeS004G026082P05LogH6 := by
  have hBridge1 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt2 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge6 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge8 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082P05LogH5_exact : hsum (q11EdgeS004G026082P05LogY ^ 2) 5 1 = q11EdgeS004G026082P05LogH5 := by
  have hBridge1 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt2 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge6 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge8 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (899033065071595127569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4704731812317597243966225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH6)) = q11EdgeS004G026082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P05LogY ^ 2) 5 0 q11EdgeS004G026082P05LogH6 q11EdgeS004G026082P05LogH5 q11EdgeS004G026082P05LogH6_exact hBridge32
theorem q11EdgeS004G026082P05LogH4_exact : hsum (q11EdgeS004G026082P05LogY ^ 2) 4 2 = q11EdgeS004G026082P05LogH4 := by
  have hBridge1 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt2 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge6 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge8 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P05LogH4 = N3.frac (1917042267891822742213948) (17250683311831189894542825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51752049935493569683628475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (899033065071595127569 : Int) * (1 : Int) * (51752049935493569683628475 : Int) = (899033065071595127569 : Int) * 4704731812317597243966225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH5) = N3.frac (899033065071595127569) (51752049935493569683628475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51752049935493569683628475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17250683311831189894542825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51752049935493569683628475 + (899033065071595127569 : Int) * 9) * (17250683311831189894542825 : Int) = (1917042267891822742213948 : Int) * 9 * 51752049935493569683628475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH5)) = N3.frac (1917042267891822742213948) (17250683311831189894542825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17250683311831189894542825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17250683311831189894542825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1917042267891822742213948 : Int) * 17250683311831189894542825 = (1917042267891822742213948 : Int) * 17250683311831189894542825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH5)) = q11EdgeS004G026082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P05LogY ^ 2) 4 1 q11EdgeS004G026082P05LogH5 q11EdgeS004G026082P05LogH4 q11EdgeS004G026082P05LogH5_exact hBridge32
theorem q11EdgeS004G026082P05LogH3_exact : hsum (q11EdgeS004G026082P05LogY ^ 2) 3 3 = q11EdgeS004G026082P05LogH3 := by
  have hBridge1 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt2 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge6 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge8 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P05LogH3 = N3.frac (81171902952090306658658949983486032962345974012509) (568118869929719391829282034541174773949002812599375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P05LogH4 = N3.frac (1917042267891822742213948) (17250683311831189894542825) := rfl
  have hInt19 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17250683311831189894542825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81159838561388484547040290648739253421286116085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (899033065071595127569 : Int) * (1917042267891822742213948 : Int) * (81159838561388484547040290648739253421286116085625 : Int) = (1723484385974587374094190678111363008551132412 : Int) * 4704731812317597243966225 * 17250683311831189894542825 := rfl
  have hBridge23 : ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH4) = N3.frac (1723484385974587374094190678111363008551132412) (81159838561388484547040290648739253421286116085625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81159838561388484547040290648739253421286116085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (568118869929719391829282034541174773949002812599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81159838561388484547040290648739253421286116085625 + (1723484385974587374094190678111363008551132412 : Int) * 7) * (568118869929719391829282034541174773949002812599375 : Int) = (81171902952090306658658949983486032962345974012509 : Int) * 7 * 81159838561388484547040290648739253421286116085625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH4)) = N3.frac (81171902952090306658658949983486032962345974012509) (568118869929719391829282034541174773949002812599375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (568118869929719391829282034541174773949002812599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (568118869929719391829282034541174773949002812599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81171902952090306658658949983486032962345974012509 : Int) * 568118869929719391829282034541174773949002812599375 = (81171902952090306658658949983486032962345974012509 : Int) * 568118869929719391829282034541174773949002812599375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH4)) = q11EdgeS004G026082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P05LogY ^ 2) 3 2 q11EdgeS004G026082P05LogH4 q11EdgeS004G026082P05LogH3 q11EdgeS004G026082P05LogH4_exact hBridge32
theorem q11EdgeS004G026082P05LogH2_exact : hsum (q11EdgeS004G026082P05LogY ^ 2) 2 4 = q11EdgeS004G026082P05LogH2 := by
  have hBridge1 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt2 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge6 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge8 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P05LogH2 = N3.frac (76377480047423359238682748172039327253887003175530080335004215052292568928) (381835274362324859186771599818915371865676901446521726522454629446708015625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P05LogH3 = N3.frac (81171902952090306658658949983486032962345974012509) (568118869929719391829282034541174773949002812599375) := rfl
  have hInt19 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (568118869929719391829282034541174773949002812599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381835274362324859186771599818915371865676901446521726522454629446708015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (899033065071595127569 : Int) * (81171902952090306658658949983486032962345974012509 : Int) * (381835274362324859186771599818915371865676901446521726522454629446708015625 : Int) = (10425174958387401328428208256252880751622886225735030513289162950965803 : Int) * 4704731812317597243966225 * 568118869929719391829282034541174773949002812599375 := rfl
  have hBridge23 : ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH3) = N3.frac (10425174958387401328428208256252880751622886225735030513289162950965803) (381835274362324859186771599818915371865676901446521726522454629446708015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381835274362324859186771599818915371865676901446521726522454629446708015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381835274362324859186771599818915371865676901446521726522454629446708015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 381835274362324859186771599818915371865676901446521726522454629446708015625 + (10425174958387401328428208256252880751622886225735030513289162950965803 : Int) * 5) * (381835274362324859186771599818915371865676901446521726522454629446708015625 : Int) = (76377480047423359238682748172039327253887003175530080335004215052292568928 : Int) * 5 * 381835274362324859186771599818915371865676901446521726522454629446708015625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH3)) = N3.frac (76377480047423359238682748172039327253887003175530080335004215052292568928) (381835274362324859186771599818915371865676901446521726522454629446708015625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381835274362324859186771599818915371865676901446521726522454629446708015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381835274362324859186771599818915371865676901446521726522454629446708015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76377480047423359238682748172039327253887003175530080335004215052292568928 : Int) * 381835274362324859186771599818915371865676901446521726522454629446708015625 = (76377480047423359238682748172039327253887003175530080335004215052292568928 : Int) * 381835274362324859186771599818915371865676901446521726522454629446708015625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH3)) = q11EdgeS004G026082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P05LogY ^ 2) 2 3 q11EdgeS004G026082P05LogH3 q11EdgeS004G026082P05LogH2 q11EdgeS004G026082P05LogH3_exact hBridge32
theorem q11EdgeS004G026082P05LogH1_exact : hsum (q11EdgeS004G026082P05LogY ^ 2) 1 5 = q11EdgeS004G026082P05LogH1 := by
  have hBridge1 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt2 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge6 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge8 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P05LogH1 = N3.frac (598879519999138682983765190233560778534151536569132134829056106206412557468669674542680435642997907) (1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P05LogH2 = N3.frac (76377480047423359238682748172039327253887003175530080335004215052292568928) (381835274362324859186771599818915371865676901446521726522454629446708015625) := rfl
  have hInt19 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381835274362324859186771599818915371865676901446521726522454629446708015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (899033065071595127569 : Int) * (76377480047423359238682748172039327253887003175530080335004215052292568928 : Int) * (1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625 : Int) = (68665879989479623436343045226175669756496722822188519566738250447163168552885200798310885576032 : Int) * 4704731812317597243966225 * 381835274362324859186771599818915371865676901446521726522454629446708015625 := rfl
  have hBridge23 : ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH2) = N3.frac (68665879989479623436343045226175669756496722822188519566738250447163168552885200798310885576032) (1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625 + (68665879989479623436343045226175669756496722822188519566738250447163168552885200798310885576032 : Int) * 3) * (1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625 : Int) = (598879519999138682983765190233560778534151536569132134829056106206412557468669674542680435642997907 : Int) * 3 * 1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH2)) = N3.frac (598879519999138682983765190233560778534151536569132134829056106206412557468669674542680435642997907) (1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (598879519999138682983765190233560778534151536569132134829056106206412557468669674542680435642997907 : Int) * 1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625 = (598879519999138682983765190233560778534151536569132134829056106206412557468669674542680435642997907 : Int) * 1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH2)) = q11EdgeS004G026082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P05LogY ^ 2) 1 4 q11EdgeS004G026082P05LogH2 q11EdgeS004G026082P05LogH1 q11EdgeS004G026082P05LogH2_exact hBridge32
theorem q11EdgeS004G026082P05LogH0_exact : hsum (q11EdgeS004G026082P05LogY ^ 2) 0 6 = q11EdgeS004G026082P05LogH0 := by
  have hBridge1 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt2 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge6 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge8 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P05LogH0 = N3.frac (8452271837296772948350454030072213165092108392117107567138588924781229865009316613213973610257499375930604217729584993513708) (8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P05LogH1 = N3.frac (598879519999138682983765190233560778534151536569132134829056106206412557468669674542680435642997907) (1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625) := rfl
  have hInt19 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (899033065071595127569 : Int) * (598879519999138682983765190233560778534151536569132134829056106206412557468669674542680435642997907 : Int) * (8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625 : Int) = (538412490473431303155757584994331530940057799940473983649203946000420184127253258674471414441264571643855884693264998083 : Int) * 4704731812317597243966225 * 1796432562357447610080986541565003808593185119538929838928468103867896182900350368025646374272265625 := rfl
  have hBridge23 : ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH1) = N3.frac (538412490473431303155757584994331530940057799940473983649203946000420184127253258674471414441264571643855884693264998083) (8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625 + (538412490473431303155757584994331530940057799940473983649203946000420184127253258674471414441264571643855884693264998083 : Int) * 1) * (8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625 : Int) = (8452271837296772948350454030072213165092108392117107567138588924781229865009316613213973610257499375930604217729584993513708 : Int) * 1 * 8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH1)) = N3.frac (8452271837296772948350454030072213165092108392117107567138588924781229865009316613213973610257499375930604217729584993513708) (8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8452271837296772948350454030072213165092108392117107567138588924781229865009316613213973610257499375930604217729584993513708 : Int) * 8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625 = (8452271837296772948350454030072213165092108392117107567138588924781229865009316613213973610257499375930604217729584993513708 : Int) * 8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P05LogY ^ 2) * q11EdgeS004G026082P05LogH1)) = q11EdgeS004G026082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P05LogY ^ 2) 0 5 q11EdgeS004G026082P05LogH1 q11EdgeS004G026082P05LogH0 q11EdgeS004G026082P05LogH1_exact hBridge32
theorem q11EdgeS004G026082P05LogP0_exact : (q11EdgeS004G026082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P05LogP0 := by
  have hBridge1 : q11EdgeS004G026082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082P05LogP1_exact : (q11EdgeS004G026082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P05LogP1 := by
  have hBridge1 : q11EdgeS004G026082P05LogP1 = N3.frac (899033065071595127569) (4704731812317597243966225) := rfl
  have hBridge2 : q11EdgeS004G026082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt4 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge8 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge10 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (899033065071595127569 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 1 * 4704731812317597243966225 := rfl
  have hBridge15 : (q11EdgeS004G026082P05LogP0 * (q11EdgeS004G026082P05LogY ^ 2)) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (899033065071595127569 : Int) * 4704731812317597243966225 = (899033065071595127569 : Int) * 4704731812317597243966225 := rfl
  have hBridge19 : (q11EdgeS004G026082P05LogP0 * (q11EdgeS004G026082P05LogY ^ 2)) = q11EdgeS004G026082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P05LogY ^ 2) 0 q11EdgeS004G026082P05LogP0 q11EdgeS004G026082P05LogP1 q11EdgeS004G026082P05LogP0_exact hBridge19
theorem q11EdgeS004G026082P05LogP2_exact : (q11EdgeS004G026082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P05LogP2 := by
  have hBridge1 : q11EdgeS004G026082P05LogP2 = N3.frac (808260452092026998959974000261621383849761) (22134501425833223058283715631474341842168940750625) := rfl
  have hBridge2 : q11EdgeS004G026082P05LogP1 = N3.frac (899033065071595127569) (4704731812317597243966225) := rfl
  have hBridge3 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt4 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge8 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge10 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge9.trans hBridge8
  have hInt11 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22134501425833223058283715631474341842168940750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (899033065071595127569 : Int) * (899033065071595127569 : Int) * (22134501425833223058283715631474341842168940750625 : Int) = (808260452092026998959974000261621383849761 : Int) * 4704731812317597243966225 * 4704731812317597243966225 := rfl
  have hBridge15 : (q11EdgeS004G026082P05LogP1 * (q11EdgeS004G026082P05LogY ^ 2)) = N3.frac (808260452092026998959974000261621383849761) (22134501425833223058283715631474341842168940750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22134501425833223058283715631474341842168940750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22134501425833223058283715631474341842168940750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (808260452092026998959974000261621383849761 : Int) * 22134501425833223058283715631474341842168940750625 = (808260452092026998959974000261621383849761 : Int) * 22134501425833223058283715631474341842168940750625 := rfl
  have hBridge19 : (q11EdgeS004G026082P05LogP1 * (q11EdgeS004G026082P05LogY ^ 2)) = q11EdgeS004G026082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P05LogY ^ 2) 1 q11EdgeS004G026082P05LogP1 q11EdgeS004G026082P05LogP2 q11EdgeS004G026082P05LogP1_exact hBridge19
theorem q11EdgeS004G026082P05LogP3_exact : (q11EdgeS004G026082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P05LogP3 := by
  have hBridge1 : q11EdgeS004G026082P05LogP3 = N3.frac (726652871620448205114243523693847843465646153698966955125161009) (104136893007906779778210436314249646872457336758142289051578535303647640625) := rfl
  have hBridge2 : q11EdgeS004G026082P05LogP2 = N3.frac (808260452092026998959974000261621383849761) (22134501425833223058283715631474341842168940750625) := rfl
  have hBridge3 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt4 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge8 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge10 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge9.trans hBridge8
  have hInt11 : (22134501425833223058283715631474341842168940750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (104136893007906779778210436314249646872457336758142289051578535303647640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (808260452092026998959974000261621383849761 : Int) * (899033065071595127569 : Int) * (104136893007906779778210436314249646872457336758142289051578535303647640625 : Int) = (726652871620448205114243523693847843465646153698966955125161009 : Int) * 22134501425833223058283715631474341842168940750625 * 4704731812317597243966225 := rfl
  have hBridge15 : (q11EdgeS004G026082P05LogP2 * (q11EdgeS004G026082P05LogY ^ 2)) = N3.frac (726652871620448205114243523693847843465646153698966955125161009) (104136893007906779778210436314249646872457336758142289051578535303647640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (104136893007906779778210436314249646872457336758142289051578535303647640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (104136893007906779778210436314249646872457336758142289051578535303647640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (726652871620448205114243523693847843465646153698966955125161009 : Int) * 104136893007906779778210436314249646872457336758142289051578535303647640625 = (726652871620448205114243523693847843465646153698966955125161009 : Int) * 104136893007906779778210436314249646872457336758142289051578535303647640625 := rfl
  have hBridge19 : (q11EdgeS004G026082P05LogP2 * (q11EdgeS004G026082P05LogY ^ 2)) = q11EdgeS004G026082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P05LogY ^ 2) 2 q11EdgeS004G026082P05LogP2 q11EdgeS004G026082P05LogP3 q11EdgeS004G026082P05LogP2_exact hBridge19
theorem q11EdgeS004G026082P05LogP4_exact : (q11EdgeS004G026082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P05LogP4 := by
  have hBridge1 : q11EdgeS004G026082P05LogP4 = N3.frac (653284958416007871559653199256991491652353194218841828442982680915463985801019757121) (489936153370212984567541784063182856889050487146980865162309482873062595336459191279721738437890625) := rfl
  have hBridge2 : q11EdgeS004G026082P05LogP3 = N3.frac (726652871620448205114243523693847843465646153698966955125161009) (104136893007906779778210436314249646872457336758142289051578535303647640625) := rfl
  have hBridge3 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt4 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge8 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge10 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge9.trans hBridge8
  have hInt11 : (104136893007906779778210436314249646872457336758142289051578535303647640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (489936153370212984567541784063182856889050487146980865162309482873062595336459191279721738437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (726652871620448205114243523693847843465646153698966955125161009 : Int) * (899033065071595127569 : Int) * (489936153370212984567541784063182856889050487146980865162309482873062595336459191279721738437890625 : Int) = (653284958416007871559653199256991491652353194218841828442982680915463985801019757121 : Int) * 104136893007906779778210436314249646872457336758142289051578535303647640625 * 4704731812317597243966225 := rfl
  have hBridge15 : (q11EdgeS004G026082P05LogP3 * (q11EdgeS004G026082P05LogY ^ 2)) = N3.frac (653284958416007871559653199256991491652353194218841828442982680915463985801019757121) (489936153370212984567541784063182856889050487146980865162309482873062595336459191279721738437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (489936153370212984567541784063182856889050487146980865162309482873062595336459191279721738437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (489936153370212984567541784063182856889050487146980865162309482873062595336459191279721738437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (653284958416007871559653199256991491652353194218841828442982680915463985801019757121 : Int) * 489936153370212984567541784063182856889050487146980865162309482873062595336459191279721738437890625 = (653284958416007871559653199256991491652353194218841828442982680915463985801019757121 : Int) * 489936153370212984567541784063182856889050487146980865162309482873062595336459191279721738437890625 := rfl
  have hBridge19 : (q11EdgeS004G026082P05LogP3 * (q11EdgeS004G026082P05LogY ^ 2)) = q11EdgeS004G026082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P05LogY ^ 2) 3 q11EdgeS004G026082P05LogP3 q11EdgeS004G026082P05LogP4 q11EdgeS004G026082P05LogP3_exact hBridge19
theorem q11EdgeS004G026082P05LogP5_exact : (q11EdgeS004G026082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P05LogP5 := by
  have hBridge1 : q11EdgeS004G026082P05LogP5 = N3.frac (587324778529913121769104289801090321213340288521103475314441511376155150734807538138297420026367391168849) (2305018206765354413740172256132877863698500454813772843587710832955062575861415279987808856048106757643352825957697744140625) := rfl
  have hBridge2 : q11EdgeS004G026082P05LogP4 = N3.frac (653284958416007871559653199256991491652353194218841828442982680915463985801019757121) (489936153370212984567541784063182856889050487146980865162309482873062595336459191279721738437890625) := rfl
  have hBridge3 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt4 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge8 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge10 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge9.trans hBridge8
  have hInt11 : (489936153370212984567541784063182856889050487146980865162309482873062595336459191279721738437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2305018206765354413740172256132877863698500454813772843587710832955062575861415279987808856048106757643352825957697744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (653284958416007871559653199256991491652353194218841828442982680915463985801019757121 : Int) * (899033065071595127569 : Int) * (2305018206765354413740172256132877863698500454813772843587710832955062575861415279987808856048106757643352825957697744140625 : Int) = (587324778529913121769104289801090321213340288521103475314441511376155150734807538138297420026367391168849 : Int) * 489936153370212984567541784063182856889050487146980865162309482873062595336459191279721738437890625 * 4704731812317597243966225 := rfl
  have hBridge15 : (q11EdgeS004G026082P05LogP4 * (q11EdgeS004G026082P05LogY ^ 2)) = N3.frac (587324778529913121769104289801090321213340288521103475314441511376155150734807538138297420026367391168849) (2305018206765354413740172256132877863698500454813772843587710832955062575861415279987808856048106757643352825957697744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2305018206765354413740172256132877863698500454813772843587710832955062575861415279987808856048106757643352825957697744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2305018206765354413740172256132877863698500454813772843587710832955062575861415279987808856048106757643352825957697744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (587324778529913121769104289801090321213340288521103475314441511376155150734807538138297420026367391168849 : Int) * 2305018206765354413740172256132877863698500454813772843587710832955062575861415279987808856048106757643352825957697744140625 = (587324778529913121769104289801090321213340288521103475314441511376155150734807538138297420026367391168849 : Int) * 2305018206765354413740172256132877863698500454813772843587710832955062575861415279987808856048106757643352825957697744140625 := rfl
  have hBridge19 : (q11EdgeS004G026082P05LogP4 * (q11EdgeS004G026082P05LogY ^ 2)) = q11EdgeS004G026082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P05LogY ^ 2) 4 q11EdgeS004G026082P05LogP4 q11EdgeS004G026082P05LogP5 q11EdgeS004G026082P05LogP4_exact hBridge19
theorem q11EdgeS004G026082P05LogP6_exact : (q11EdgeS004G026082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P05LogP6 := by
  have hBridge1 : q11EdgeS004G026082P05LogP6 = N3.frac (528024395834243580491079854200068524413438045659672259415369860399523815475616015959172893189571693049835597706580468173898081) (10844492485340223959538645042341777179761924855807189074503987303564865722129161087659600477588753610254939384155559929843407261489858407129150390625) := rfl
  have hBridge2 : q11EdgeS004G026082P05LogP5 = N3.frac (587324778529913121769104289801090321213340288521103475314441511376155150734807538138297420026367391168849) (2305018206765354413740172256132877863698500454813772843587710832955062575861415279987808856048106757643352825957697744140625) := rfl
  have hBridge3 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hInt4 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge8 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge10 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge9.trans hBridge8
  have hInt11 : (2305018206765354413740172256132877863698500454813772843587710832955062575861415279987808856048106757643352825957697744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10844492485340223959538645042341777179761924855807189074503987303564865722129161087659600477588753610254939384155559929843407261489858407129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (587324778529913121769104289801090321213340288521103475314441511376155150734807538138297420026367391168849 : Int) * (899033065071595127569 : Int) * (10844492485340223959538645042341777179761924855807189074503987303564865722129161087659600477588753610254939384155559929843407261489858407129150390625 : Int) = (528024395834243580491079854200068524413438045659672259415369860399523815475616015959172893189571693049835597706580468173898081 : Int) * 2305018206765354413740172256132877863698500454813772843587710832955062575861415279987808856048106757643352825957697744140625 * 4704731812317597243966225 := rfl
  have hBridge15 : (q11EdgeS004G026082P05LogP5 * (q11EdgeS004G026082P05LogY ^ 2)) = N3.frac (528024395834243580491079854200068524413438045659672259415369860399523815475616015959172893189571693049835597706580468173898081) (10844492485340223959538645042341777179761924855807189074503987303564865722129161087659600477588753610254939384155559929843407261489858407129150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10844492485340223959538645042341777179761924855807189074503987303564865722129161087659600477588753610254939384155559929843407261489858407129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10844492485340223959538645042341777179761924855807189074503987303564865722129161087659600477588753610254939384155559929843407261489858407129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (528024395834243580491079854200068524413438045659672259415369860399523815475616015959172893189571693049835597706580468173898081 : Int) * 10844492485340223959538645042341777179761924855807189074503987303564865722129161087659600477588753610254939384155559929843407261489858407129150390625 = (528024395834243580491079854200068524413438045659672259415369860399523815475616015959172893189571693049835597706580468173898081 : Int) * 10844492485340223959538645042341777179761924855807189074503987303564865722129161087659600477588753610254939384155559929843407261489858407129150390625 := rfl
  have hBridge19 : (q11EdgeS004G026082P05LogP5 * (q11EdgeS004G026082P05LogY ^ 2)) = q11EdgeS004G026082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P05LogY ^ 2) 5 q11EdgeS004G026082P05LogP5 q11EdgeS004G026082P05LogP6 q11EdgeS004G026082P05LogP5_exact hBridge19
def q11EdgeS004G026082P05LogPositive : QI := ⟨((91465385469 : Rat) / 137438953472), ((365861541877 : Rat) / 549755813888)⟩
theorem q11EdgeS004G026082P05LogPositive_exact : logPos q11EdgeS004G026082P05LogArgument q11EdgeS004G026082P05LogK = q11EdgeS004G026082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082P05LogArgument q11EdgeS004G026082P05LogK q11EdgeS004G026082P05LogDown q11EdgeS004G026082P05LogUp q11EdgeS004G026082P05LogY q11EdgeS004G026082P05LogH0 q11EdgeS004G026082P05LogP6 q11EdgeS004G026082P05LogPositive
    q11EdgeS004G026082P05LogDown_exact q11EdgeS004G026082P05LogUp_exact q11EdgeS004G026082P05LogY_exact q11EdgeS004G026082P05LogH0_exact q11EdgeS004G026082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P05LogDown = N3.frac (1069527747689) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082P05LogUp = N3.frac (534763873845) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G026082P05LogY = N3.frac (-29983880087) (2169039375465) := rfl
  have hBridge7 : q11EdgeS004G026082P05LogH0 = N3.frac (8452271837296772948350454030072213165092108392117107567138588924781229865009316613213973610257499375930604217729584993513708) (8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625) := rfl
  have hBridge8 : q11EdgeS004G026082P05LogP6 = N3.frac (528024395834243580491079854200068524413438045659672259415369860399523815475616015959172893189571693049835597706580468173898081) (10844492485340223959538645042341777179761924855807189074503987303564865722129161087659600477588753610254939384155559929843407261489858407129150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1069527747689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1069527747688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2169039375465 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2169039375464 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-29983880087 : Int) * 1 < (0 : Int) * 2169039375465 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29983880086 rfl
  have hBridge16 : q11EdgeS004G026082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G026082P05LogY) = N3.frac (29983880087) (2169039375465) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-29983880087) (2169039375465))
  have hInt18 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-29983880087 : Int) * (8452271837296772948350454030072213165092108392117107567138588924781229865009316613213973610257499375930604217729584993513708 : Int) * (18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625 : Int) = (-253431905232233614315405458089691131492824512339245729354363752031026658980822546468424744402743334480380570897860315837789693462732596 : Int) * 2169039375465 * 8451733424806299517047298272487218833561168334317167093154939720835229444825189359955299138843058111358960361844891728515625 := rfl
  have hBridge22 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogH0) = N3.frac (-253431905232233614315405458089691131492824512339245729354363752031026658980822546468424744402743334480380570897860315837789693462732596) (18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-253431905232233614315405458089691131492824512339245729354363752031026658980822546468424744402743334480380570897860315837789693462732596 : Int) * (18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625 : Int) = (-506863810464467228630810916179382262985649024678491458708727504062053317961645092936849488805486668960761141795720631675579386925465192 : Int) * 1 * 18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogH0)) = N3.frac (-506863810464467228630810916179382262985649024678491458708727504062053317961645092936849488805486668960761141795720631675579386925465192) (18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10844492485340223959538645042341777179761924855807189074503987303564865722129161087659600477588753610254939384155559929843407261489858407129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23522131207637245045240932072173326855068994526626285568619299975576625714043621795641559938420525859895137741240207426634923301709608424830692066877310791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29983880087 : Int) * (528024395834243580491079854200068524413438045659672259415369860399523815475616015959172893189571693049835597706580468173898081 : Int) * (23522131207637245045240932072173326855068994526626285568619299975576625714043621795641559938420525859895137741240207426634923301709608424830692066877310791015625 : Int) = (15832220167704581845794070921476297943195558372463243838030806618973251995121585494976518317096976603295841876698080968542479924063413047 : Int) * 2169039375465 * 10844492485340223959538645042341777179761924855807189074503987303564865722129161087659600477588753610254939384155559929843407261489858407129150390625 := rfl
  have hBridge32 : ((-q11EdgeS004G026082P05LogY) * q11EdgeS004G026082P05LogP6) = N3.frac (15832220167704581845794070921476297943195558372463243838030806618973251995121585494976518317096976603295841876698080968542479924063413047) (23522131207637245045240932072173326855068994526626285568619299975576625714043621795641559938420525859895137741240207426634923301709608424830692066877310791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2169039375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-29983880087 : Int) * (-29983880087 : Int) * (4704731812317597243966225 : Int) = (899033065071595127569 : Int) * 2169039375465 * 2169039375465 := rfl
  have hBridge37 : (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) = N3.frac (899033065071595127569) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G026082P05LogY ^ 2) = (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogY) := pow_two q11EdgeS004G026082P05LogY
  have hBridge39 : (q11EdgeS004G026082P05LogY ^ 2) = N3.frac (899033065071595127569) (4704731812317597243966225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4704731812317597243966225 - (899033065071595127569 : Int) * 1) * (4704731812317597243966225 : Int) = (4703832779252525648838656 : Int) * 1 * 4704731812317597243966225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G026082P05LogY ^ 2)) = N3.frac (4703832779252525648838656) (4704731812317597243966225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (23522131207637245045240932072173326855068994526626285568619299975576625714043621795641559938420525859895137741240207426634923301709608424830692066877310791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4704731812317597243966225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (23517636334271402534511073748718166128954923614209559028547150063794156705755550025596165458748021257341353666417378125816110983869545922734514923110400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4703832779252525648838656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15832220167704581845794070921476297943195558372463243838030806618973251995121585494976518317096976603295841876698080968542479924063413047 : Int) * 4704731812317597243966225 * (23517636334271402534511073748718166128954923614209559028547150063794156705755550025596165458748021257341353666417378125816110983869545922734514923110400000000000 : Int) = (15832220167704581845794070921476297943195558372463243838030806618973251995121585494976518317096976603295841876698080968542479924063413047 : Int) * 23522131207637245045240932072173326855068994526626285568619299975576625714043621795641559938420525859895137741240207426634923301709608424830692066877310791015625 * (4703832779252525648838656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G026082P05LogY) * q11EdgeS004G026082P05LogP6) / ((1 : Rat) - (q11EdgeS004G026082P05LogY ^ 2))) = N3.frac (15832220167704581845794070921476297943195558372463243838030806618973251995121585494976518317096976603295841876698080968542479924063413047) (23517636334271402534511073748718166128954923614209559028547150063794156705755550025596165458748021257341353666417378125816110983869545922734514923110400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23517636334271402534511073748718166128954923614209559028547150063794156705755550025596165458748021257341353666417378125816110983869545922734514923110400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11758818167135701267255536874359083064477461807104779514273575031897078352877775012798082729374010628670676833208689062908055491934772961367257461555200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15832220167704581845794070921476297943195558372463243838030806618973251995121585494976518317096976603295841876698080968542479924063413047 : Int) * (11758818167135701267255536874359083064477461807104779514273575031897078352877775012798082729374010628670676833208689062908055491934772961367257461555200000000000 : Int) = (15832220167704581845794070921476297943195558372463243838030806618973251995121585494976518317096976603295841876698080968542479924063413047 : Int) * 1 * 23517636334271402534511073748718166128954923614209559028547150063794156705755550025596165458748021257341353666417378125816110983869545922734514923110400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G026082P05LogY) * q11EdgeS004G026082P05LogP6) / ((1 : Rat) - (q11EdgeS004G026082P05LogY ^ 2)))) = N3.frac (15832220167704581845794070921476297943195558372463243838030806618973251995121585494976518317096976603295841876698080968542479924063413047) (11758818167135701267255536874359083064477461807104779514273575031897078352877775012798082729374010628670676833208689062908055491934772961367257461555200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G026082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G026082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G026082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G026082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((534763873845 : Int) * 1099511627776 - (1069527747689 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G026082P05LogUp - q11EdgeS004G026082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1069527747689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1069527747689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1069527747689 : Int) = (1 : Int) * 1099511627776 * (1069527747689 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G026082P05LogUp - q11EdgeS004G026082P05LogDown) / q11EdgeS004G026082P05LogDown) = N3.frac (1) (1069527747689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11758818167135701267255536874359083064477461807104779514273575031897078352877775012798082729374010628670676833208689062908055491934772961367257461555200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25869399967698542787962181123589982741850415975630514931401865070173572376331105028155782004622823383075489033059115938397722082256500515007966415421440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-506863810464467228630810916179382262985649024678491458708727504062053317961645092936849488805486668960761141795720631675579386925465192 : Int) * 11758818167135701267255536874359083064477461807104779514273575031897078352877775012798082729374010628670676833208689062908055491934772961367257461555200000000000 - (15832220167704581845794070921476297943195558372463243838030806618973251995121585494976518317096976603295841876698080968542479924063413047 : Int) * 18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625) * (25869399967698542787962181123589982741850415975630514931401865070173572376331105028155782004622823383075489033059115938397722082256500515007966415421440000000000 : Int) = (-715260781883880083224615477061143242101471098593495699520365219038297509962608129643461897984683662229970198986250478633922154745549963525262523345615145127289 : Int) * 18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625 * 11758818167135701267255536874359083064477461807104779514273575031897078352877775012798082729374010628670676833208689062908055491934772961367257461555200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P05LogY) * q11EdgeS004G026082P05LogP6) / ((1 : Rat) - (q11EdgeS004G026082P05LogY ^ 2))))) = N3.frac (-715260781883880083224615477061143242101471098593495699520365219038297509962608129643461897984683662229970198986250478633922154745549963525262523345615145127289) (25869399967698542787962181123589982741850415975630514931401865070173572376331105028155782004622823383075489033059115938397722082256500515007966415421440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G026082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25869399967698542787962181123589982741850415975630514931401865070173572376331105028155782004622823383075489033059115938397722082256500515007966415421440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1263154295297780409568465875175292126066914842560083736884856692879568963688042237702919043194473798001732862942339645429576273547680689209373360128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-715260781883880083224615477061143242101471098593495699520365219038297509962608129643461897984683662229970198986250478633922154745549963525262523345615145127289 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 25869399967698542787962181123589982741850415975630514931401865070173572376331105028155782004622823383075489033059115938397722082256500515007966415421440000000000) * (1263154295297780409568465875175292126066914842560083736884856692879568963688042237702919043194473798001732862942339645429576273547680689209373360128000000000000000000000 : Int) = (840626995532417241684853450302245219912285269578557893346353496876165632788399485794311697824540389689599224366013180422089328182268564828034510814170903765381522522251 : Int) * 25869399967698542787962181123589982741850415975630514931401865070173572376331105028155782004622823383075489033059115938397722082256500515007966415421440000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P05LogY) * q11EdgeS004G026082P05LogP6) / ((1 : Rat) - (q11EdgeS004G026082P05LogY ^ 2))))) + ((q11EdgeS004G026082P05LogK : Rat) * L2.lo)) = N3.frac (840626995532417241684853450302245219912285269578557893346353496876165632788399485794311697824540389689599224366013180422089328182268564828034510814170903765381522522251) (1263154295297780409568465875175292126066914842560083736884856692879568963688042237702919043194473798001732862942339645429576273547680689209373360128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11758818167135701267255536874359083064477461807104779514273575031897078352877775012798082729374010628670676833208689062908055491934772961367257461555200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (129346999838492713939810905617949913709252079878152574657009325350867861881655525140778910023114116915377445165295579691988610411282502575039832077107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-506863810464467228630810916179382262985649024678491458708727504062053317961645092936849488805486668960761141795720631675579386925465192 : Int) * 11758818167135701267255536874359083064477461807104779514273575031897078352877775012798082729374010628670676833208689062908055491934772961367257461555200000000000 + (15832220167704581845794070921476297943195558372463243838030806618973251995121585494976518317096976603295841876698080968542479924063413047 : Int) * 18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625) * (129346999838492713939810905617949913709252079878152574657009325350867861881655525140778910023114116915377445165295579691988610411282502575039832077107200000000000 : Int) = (-3576303909419400416122729076462026709706748023407206019047075792907293358448603970471692078379525636268961511528276259684338265206462459845004682169746330549411 : Int) * 18332142589338521443054002965821250530942302345743042438964839928560167523173607405417805124433399088512741805687734370020075581494140625 * 11758818167135701267255536874359083064477461807104779514273575031897078352877775012798082729374010628670676833208689062908055491934772961367257461555200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P05LogY) * q11EdgeS004G026082P05LogP6) / ((1 : Rat) - (q11EdgeS004G026082P05LogY ^ 2))))) = N3.frac (-3576303909419400416122729076462026709706748023407206019047075792907293358448603970471692078379525636268961511528276259684338265206462459845004682169746330549411) (129346999838492713939810905617949913709252079878152574657009325350867861881655525140778910023114116915377445165295579691988610411282502575039832077107200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (129346999838492713939810905617949913709252079878152574657009325350867861881655525140778910023114116915377445165295579691988610411282502575039832077107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1069527747689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (129346999838492713939810905617949913709252079878152574657009325350867861881655525140778910023114116915377445165295579691988610411282502575039832077107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3576303909419400416122729076462026709706748023407206019047075792907293358448603970471692078379525636268961511528276259684338265206462459845004682169746330549411 : Int) * 1069527747689 + (1 : Int) * 129346999838492713939810905617949913709252079878152574657009325350867861881655525140778910023114116915377445165295579691988610411282502575039832077107200000000000) * (129346999838492713939810905617949913709252079878152574657009325350867861881655525140778910023114116915377445165295579691988610411282502575039832077107200000000000 : Int) = (-3576303909298461992488577077172306385969010894223636368403245338489536076778909154399532898700888243026527986359208583010207107332432808666561648364946330549411 : Int) * 129346999838492713939810905617949913709252079878152574657009325350867861881655525140778910023114116915377445165295579691988610411282502575039832077107200000000000 * 1069527747689 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P05LogY) * q11EdgeS004G026082P05LogP6) / ((1 : Rat) - (q11EdgeS004G026082P05LogY ^ 2))))) + ((q11EdgeS004G026082P05LogUp - q11EdgeS004G026082P05LogDown) / q11EdgeS004G026082P05LogDown)) = N3.frac (-3576303909298461992488577077172306385969010894223636368403245338489536076778909154399532898700888243026527986359208583010207107332432808666561648364946330549411) (129346999838492713939810905617949913709252079878152574657009325350867861881655525140778910023114116915377445165295579691988610411282502575039832077107200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G026082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (129346999838492713939810905617949913709252079878152574657009325350867861881655525140778910023114116915377445165295579691988610411282502575039832077107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1263154295297780409568465875175292126066914842560083736884856692879568963688042237702919043194473798001732862942339645429576273547680689209373360128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3576303909298461992488577077172306385969010894223636368403245338489536076778909154399532898700888243026527986359208583010207107332432808666561648364946330549411 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 129346999838492713939810905617949913709252079878152574657009325350867861881655525140778910023114116915377445165295579691988610411282502575039832077107200000000000) * (1263154295297780409568465875175292126066914842560083736884856692879568963688042237702919043194473798001732862942339645429576273547680689209373360128000000000000000000000 : Int) = (840626995533598280979422271669158330639611006925841018765375301920893211379133282856505491311885952123818969664794019553678987474852672139086655138139769953487712288629 : Int) * 129346999838492713939810905617949913709252079878152574657009325350867861881655525140778910023114116915377445165295579691988610411282502575039832077107200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P05LogY) * q11EdgeS004G026082P05LogP6) / ((1 : Rat) - (q11EdgeS004G026082P05LogY ^ 2))))) + ((q11EdgeS004G026082P05LogUp - q11EdgeS004G026082P05LogDown) / q11EdgeS004G026082P05LogDown)) + ((q11EdgeS004G026082P05LogK : Rat) * L2.hi)) = N3.frac (840626995533598280979422271669158330639611006925841018765375301920893211379133282856505491311885952123818969664794019553678987474852672139086655138139769953487712288629) (1263154295297780409568465875175292126066914842560083736884856692879568963688042237702919043194473798001732862942339645429576273547680689209373360128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1263154295297780409568465875175292126066914842560083736884856692879568963688042237702919043194473798001732862942339645429576273547680689209373360128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (731723083752 : Int) * 1263154295297780409568465875175292126066914842560083736884856692879568963688042237702919043194473798001732862942339645429576273547680689209373360128000000000000000000000 ≤ (840626995532417241684853450302245219912285269578557893346353496876165632788399485794311697824540389689599224366013180422089328182268564828034510814170903765381522522251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 420046770549800186787302890144592995543116523171407639788023138197019295858520058312985387877104647853864097866388349562761818764220647614724006675685426113402189643776 rfl
  have hInt115 : (840626995532417241684853450302245219912285269578557893346353496876165632788399485794311697824540389689599224366013180422089328182268564828034510814170903765381522522251 : Int) * 1099511627776 < ((731723083752 : Int)+1) * 1263154295297780409568465875175292126066914842560083736884856692879568963688042237702919043194473798001732862942339645429576273547680689209373360128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 843107524747980222781162985030699130523798319388676097096833554682549667829522179389933655317369150147868765075951295866814454783460041594649353452314573886597810356223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P05LogY) * q11EdgeS004G026082P05LogP6) / ((1 : Rat) - (q11EdgeS004G026082P05LogY ^ 2))))) + ((q11EdgeS004G026082P05LogK : Rat) * L2.lo))) = N3.frac (731723083752) 1099511627776 := root129_rdn_cert (731723083752 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1263154295297780409568465875175292126066914842560083736884856692879568963688042237702919043194473798001732862942339645429576273547680689209373360128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((731723083754 : Int)-1) * 1263154295297780409568465875175292126066914842560083736884856692879568963688042237702919043194473798001732862942339645429576273547680689209373360128000000000000000000000 < (840626995533598280979422271669158330639611006925841018765375301920893211379133282856505491311885952123818969664794019553678987474852672139086655138139769953487712288629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455458912490803314411240739126949623566907121216750841269314868094135650320422407445773354141819927794775136777393255411582020179345519267637801777450346884830125359103 rfl
  have hInt119 : (840626995533598280979422271669158330639611006925841018765375301920893211379133282856505491311885952123818969664794019553678987474852672139086655138139769953487712288629 : Int) * 1099511627776 ≤ (731723083754 : Int) * 1263154295297780409568465875175292126066914842560083736884856692879568963688042237702919043194473798001732862942339645429576273547680689209373360128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 807695382806977095157225136048342502500007721343332895615541824785433313367619830257145689052653870206957726164946390017994253368335169941735558350549653115169874640896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P05LogY) * q11EdgeS004G026082P05LogP6) / ((1 : Rat) - (q11EdgeS004G026082P05LogY ^ 2))))) + ((q11EdgeS004G026082P05LogUp - q11EdgeS004G026082P05LogDown) / q11EdgeS004G026082P05LogDown)) + ((q11EdgeS004G026082P05LogK : Rat) * L2.hi))) = N3.frac (731723083754) 1099511627776 := root129_rup_cert (731723083754 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G026082P05LogPositive.lo = N3.frac (91465385469) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G026082P05LogPositive.hi = N3.frac (365861541877) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (731723083752 : Int) * 137438953472 = (91465385469 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P05LogY) * q11EdgeS004G026082P05LogP6) / ((1 : Rat) - (q11EdgeS004G026082P05LogY ^ 2))))) + ((q11EdgeS004G026082P05LogK : Rat) * L2.lo))) = q11EdgeS004G026082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (731723083754 : Int) * 549755813888 = (365861541877 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G026082P05LogY * q11EdgeS004G026082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P05LogY) * q11EdgeS004G026082P05LogP6) / ((1 : Rat) - (q11EdgeS004G026082P05LogY ^ 2))))) + ((q11EdgeS004G026082P05LogUp - q11EdgeS004G026082P05LogDown) / q11EdgeS004G026082P05LogDown)) + ((q11EdgeS004G026082P05LogK : Rat) * L2.hi))) = q11EdgeS004G026082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G026082P05LogValue : QI := ⟨((91465385469 : Rat) / 137438953472), ((365861541877 : Rat) / 549755813888)⟩
theorem q11EdgeS004G026082P05LogValue_exact : logI q11EdgeS004G026082P05LogArgument = q11EdgeS004G026082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082P05LogArgument q11EdgeS004G026082P05LogK q11EdgeS004G026082P05LogPositive q11EdgeS004G026082P05LogValue q11EdgeS004G026082P05LogK_exact q11EdgeS004G026082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P05LogArgument = N3.frac (17598794914412555840098563247878717869517209) (9046085847254626884191453072657518506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9046085847254626884191453072657518506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9046085847254626884191453072657518506249999 rfl
  have hInt7 : (0 : Int) * 9046085847254626884191453072657518506250000 < (17598794914412555840098563247878717869517209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17598794914412555840098563247878717869517208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P05LogPositive.lo = N3.frac (91465385469) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G026082P05LogPositive.hi = N3.frac (365861541877) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G026082P05LogValue.lo = N3.frac (91465385469) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G026082P05LogValue.hi = N3.frac (365861541877) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (91465385469 : Int) * 137438953472 = (91465385469 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G026082P05LogPositive.lo = q11EdgeS004G026082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (365861541877 : Int) * 549755813888 = (365861541877 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G026082P05LogPositive.hi = q11EdgeS004G026082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082P05AtanMagnitude : Rat := ((3308035519855514752453 : Rat) / 2579863545575000000000)
def q11EdgeS004G026082P05AtanReduced : Rat := ((2579863545575000000000 : Rat) / 3308035519855514752453)
def q11EdgeS004G026082P05AtanRatio : Rat := ((395347622733455742641 : Rat) / 20971732716147059009812)
def q11EdgeS004G026082P05AtanDown : Rat := ((10363695601 : Rat) / 549755813888)
def q11EdgeS004G026082P05AtanUp : Rat := ((20727391203 : Rat) / 1099511627776)
def q11EdgeS004G026082P05AtanIndex : Nat := 3
theorem q11EdgeS004G026082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082P05AtanArgument = q11EdgeS004G026082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082P05AtanArgument = N3.frac (3308035519855514752453) (2579863545575000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2579863545575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2579863545574999999999 rfl
  have hInt5 : (0 : Int) * 2579863545575000000000 ≤ (3308035519855514752453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3308035519855514752453 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082P05AtanMagnitude = N3.frac (3308035519855514752453) (2579863545575000000000) := rfl
  have hInt8 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3308035519855514752453 : Int) * 2579863545575000000000 = (3308035519855514752453 : Int) * 2579863545575000000000 := rfl
  have hBridge11 : q11EdgeS004G026082P05AtanArgument = q11EdgeS004G026082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082P05AtanMagnitude = q11EdgeS004G026082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G026082P05AtanMagnitude = N3.frac (3308035519855514752453) (2579863545575000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2579863545575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2579863545574999999999 rfl
  have hInt5 : (1 : Int) * 2579863545575000000000 < (3308035519855514752453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728171974280514752452 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G026082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3308035519855514752453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3308035519855514752453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2579863545575000000000 * (3308035519855514752453 : Int) = (2579863545575000000000 : Int) * 1 * (3308035519855514752453 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G026082P05AtanMagnitude) = N3.frac (2579863545575000000000) (3308035519855514752453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G026082P05AtanReduced = N3.frac (2579863545575000000000) (3308035519855514752453) := rfl
  have hInt14 : (3308035519855514752453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3308035519855514752453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2579863545575000000000 : Int) * 3308035519855514752453 = (2579863545575000000000 : Int) * 3308035519855514752453 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G026082P05AtanMagnitude) = q11EdgeS004G026082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G026082P05AtanIndex_exact : atIdx q11EdgeS004G026082P05AtanReduced = q11EdgeS004G026082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G026082P05AtanReduced = N3.frac (2579863545575000000000) (3308035519855514752453) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3308035519855514752453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3308035519855514752452 rfl
  have hInt12 : (1 : Int) * 3308035519855514752453 ≤ (2579863545575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17330872844744485247547 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3308035519855514752453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3308035519855514752452 rfl
  have hInt24 : (3 : Int) * 3308035519855514752453 ≤ (2579863545575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10714801805033455742641 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (3308035519855514752453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3308035519855514752452 rfl
  have hInt36 : (5 : Int) * 3308035519855514752453 ≤ (2579863545575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4098730765322426237735 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G026082P05AtanIndex]
theorem q11EdgeS004G026082P05AtanRatio_exact : (q11EdgeS004G026082P05AtanReduced - (q11EdgeS004G026082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082P05AtanReduced * ((q11EdgeS004G026082P05AtanIndex : Rat) / 4)) = q11EdgeS004G026082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G026082P05AtanReduced = N3.frac (2579863545575000000000) (3308035519855514752453) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G026082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G026082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G026082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3308035519855514752453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13232142079422059009812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2579863545575000000000 : Int) * 4 - (3 : Int) * 3308035519855514752453) * (13232142079422059009812 : Int) = (395347622733455742641 : Int) * 3308035519855514752453 * 4 := rfl
  have hBridge16 : (q11EdgeS004G026082P05AtanReduced - ((q11EdgeS004G026082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (395347622733455742641) (13232142079422059009812) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3308035519855514752453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3308035519855514752453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2579863545575000000000 : Int) * (3 : Int) * (3308035519855514752453 : Int) = (1934897659181250000000 : Int) * 3308035519855514752453 * 4 := rfl
  have hBridge22 : (q11EdgeS004G026082P05AtanReduced * ((q11EdgeS004G026082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1934897659181250000000) (3308035519855514752453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3308035519855514752453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3308035519855514752453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3308035519855514752453 + (1934897659181250000000 : Int) * 1) * (3308035519855514752453 : Int) = (5242933179036764752453 : Int) * 1 * 3308035519855514752453 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082P05AtanReduced * ((q11EdgeS004G026082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5242933179036764752453) (3308035519855514752453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13232142079422059009812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3308035519855514752453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20971732716147059009812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5242933179036764752453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (395347622733455742641 : Int) * 3308035519855514752453 * (20971732716147059009812 : Int) = (395347622733455742641 : Int) * 13232142079422059009812 * (5242933179036764752453 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P05AtanReduced - ((q11EdgeS004G026082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P05AtanReduced * ((q11EdgeS004G026082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (395347622733455742641) (20971732716147059009812) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082P05AtanRatio = N3.frac (395347622733455742641) (20971732716147059009812) := rfl
  have hInt35 : (20971732716147059009812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20971732716147059009812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (395347622733455742641 : Int) * 20971732716147059009812 = (395347622733455742641 : Int) * 20971732716147059009812 := rfl
  have hBridge38 : ((q11EdgeS004G026082P05AtanReduced - ((q11EdgeS004G026082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P05AtanReduced * ((q11EdgeS004G026082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082P05AtanDown_exact : rdn q11EdgeS004G026082P05AtanRatio = q11EdgeS004G026082P05AtanDown := by
  have hBridge1 : q11EdgeS004G026082P05AtanRatio = N3.frac (395347622733455742641) (20971732716147059009812) := rfl
  have hInt2 : 0 < (20971732716147059009812 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20727391202 : Int) * 20971732716147059009812 ≤ (395347622733455742641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17671751906708762722392 rfl
  have hInt4 : (395347622733455742641 : Int) * 1099511627776 < ((20727391202 : Int)+1) * 20971732716147059009812 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3299980809438296287419 rfl
  have hBridge5 : (rdn q11EdgeS004G026082P05AtanRatio) = N3.frac (20727391202) 1099511627776 := root129_rdn_cert (20727391202 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20727391202 : Int) * 549755813888 = (10363695601 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082P05AtanRatio) = q11EdgeS004G026082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082P05AtanUp_exact : rup q11EdgeS004G026082P05AtanRatio = q11EdgeS004G026082P05AtanUp := by
  have hBridge1 : q11EdgeS004G026082P05AtanRatio = N3.frac (395347622733455742641) (20971732716147059009812) := rfl
  have hInt2 : 0 < (20971732716147059009812 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20727391203 : Int)-1) * 20971732716147059009812 < (395347622733455742641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17671751906708762722391 rfl
  have hInt4 : (395347622733455742641 : Int) * 1099511627776 ≤ (20727391203 : Int) * 20971732716147059009812 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3299980809438296287420 rfl
  have hBridge5 : (rup q11EdgeS004G026082P05AtanRatio) = N3.frac (20727391203) 1099511627776 := root129_rup_cert (20727391203 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P05AtanUp = N3.frac (20727391203) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20727391203 : Int) * 1099511627776 = (20727391203 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082P05AtanRatio) = q11EdgeS004G026082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082P05AtanH0 : Rat := ((1248107720609588160806010070833345858664800625643250444178056852042459209827345299717232698674745659019930291516947926771 : Rat) / (495 * 2 ^ 390))
def q11EdgeS004G026082P05AtanH1 : Rat := ((1376416917799417655513256707279393148282150223247074298383719747991046159940118957339946476283309 : Rat) / (495 * 2 ^ 312))
def q11EdgeS004G026082P05AtanH2 : Rat := ((2732397974613750689864779649819272377283212599581694999882396317843665331 : Rat) / (495 * 2 ^ 234))
def q11EdgeS004G026082P05AtanH3 : Rat := ((9040542570101436245047838720542569873367894221439 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G026082P05AtanH4 : Rat := ((3323579348261638549681175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G026082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P05AtanP1 : Rat := ((107406186510186751201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G026082P05AtanP2 : Rat := ((11536088900661022448751179873031074942401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G026082P05AtanP3 : Rat := ((1239047316062493017874907357661525998080764893966324392573601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G026082P05AtanP4 : Rat := ((133081347123954437467815560668107392217883562776441717906869496642191225467644801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G026082P05AtanP5 : Rat := ((14293759990222355500816426618465356732064981918923460396676691351906620582311514145265578963228156001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G026082P05AtanP6 : Rat := ((1535238251441667468137193347801445139289382319570277456363457536368741842886230170240496002230372590462124939480202107201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G026082P05AtanH6_exact : hsum (-q11EdgeS004G026082P05AtanDown ^ 2) 6 0 = q11EdgeS004G026082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10363695601 : Int) * (10363695601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05AtanDown ^ 2) = (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) := pow_two q11EdgeS004G026082P05AtanDown
  have hBridge8 : (q11EdgeS004G026082P05AtanDown ^ 2) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P05AtanDown ^ 2)) = N3.frac (-107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082P05AtanH5_exact : hsum (-q11EdgeS004G026082P05AtanDown ^ 2) 5 1 = q11EdgeS004G026082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10363695601 : Int) * (10363695601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05AtanDown ^ 2) = (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) := pow_two q11EdgeS004G026082P05AtanDown
  have hBridge8 : (q11EdgeS004G026082P05AtanDown ^ 2) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P05AtanDown ^ 2)) = N3.frac (-107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-107406186510186751201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH6)) = q11EdgeS004G026082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P05AtanDown ^ 2) 5 0 q11EdgeS004G026082P05AtanH6 q11EdgeS004G026082P05AtanH5 q11EdgeS004G026082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_962a9fcf0a6881f2 : q11EdgeS004G026082P05AtanH4 = N3.frac (3323579348261638549681175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanH4_exact : hsum (-q11EdgeS004G026082P05AtanDown ^ 2) 4 2 = q11EdgeS004G026082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10363695601 : Int) * (10363695601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05AtanDown ^ 2) = (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) := pow_two q11EdgeS004G026082P05AtanDown
  have hBridge8 : (q11EdgeS004G026082P05AtanDown ^ 2) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P05AtanDown ^ 2)) = N3.frac (-107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P05AtanH4 = N3.frac (3323579348261638549681175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_962a9fcf0a6881f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-107406186510186751201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-107406186510186751201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH5) = N3.frac (-107406186510186751201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-107406186510186751201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323579348261638549681175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH5)) = N3.frac (3323579348261638549681175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323579348261638549681175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323579348261638549681175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH5)) = q11EdgeS004G026082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P05AtanDown ^ 2) 4 1 q11EdgeS004G026082P05AtanH5 q11EdgeS004G026082P05AtanH4 q11EdgeS004G026082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2ee31c47db889251 : q11EdgeS004G026082P05AtanH3 = N3.frac (9040542570101436245047838720542569873367894221439) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanH3_exact : hsum (-q11EdgeS004G026082P05AtanDown ^ 2) 3 3 = q11EdgeS004G026082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10363695601 : Int) * (10363695601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05AtanDown ^ 2) = (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) := pow_two q11EdgeS004G026082P05AtanDown
  have hBridge8 : (q11EdgeS004G026082P05AtanDown ^ 2) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P05AtanDown ^ 2)) = N3.frac (-107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P05AtanH3 = N3.frac (9040542570101436245047838720542569873367894221439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2ee31c47db889251
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P05AtanH4 = N3.frac (3323579348261638549681175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_962a9fcf0a6881f2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-107406186510186751201 : Int) * (3323579348261638549681175 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-356972983360794476780168841347330107598341175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH4) = N3.frac (-356972983360794476780168841347330107598341175) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-356972983360794476780168841347330107598341175 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040542570101436245047838720542569873367894221439 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH4)) = N3.frac (9040542570101436245047838720542569873367894221439) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040542570101436245047838720542569873367894221439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040542570101436245047838720542569873367894221439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH4)) = q11EdgeS004G026082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P05AtanDown ^ 2) 3 2 q11EdgeS004G026082P05AtanH4 q11EdgeS004G026082P05AtanH3 q11EdgeS004G026082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a71cc5028a56841c : q11EdgeS004G026082P05AtanH2 = N3.frac (2732397974613750689864779649819272377283212599581694999882396317843665331) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanH2_exact : hsum (-q11EdgeS004G026082P05AtanDown ^ 2) 2 4 = q11EdgeS004G026082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10363695601 : Int) * (10363695601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05AtanDown ^ 2) = (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) := pow_two q11EdgeS004G026082P05AtanDown
  have hBridge8 : (q11EdgeS004G026082P05AtanDown ^ 2) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P05AtanDown ^ 2)) = N3.frac (-107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P05AtanH2 = N3.frac (2732397974613750689864779649819272377283212599581694999882396317843665331) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a71cc5028a56841c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P05AtanH3 = N3.frac (9040542570101436245047838720542569873367894221439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2ee31c47db889251
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-107406186510186751201 : Int) * (9040542570101436245047838720542569873367894221439 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-138715743062513991876734328485940377485310679555615192392654956171177 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH3) = N3.frac (-138715743062513991876734328485940377485310679555615192392654956171177) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-138715743062513991876734328485940377485310679555615192392654956171177 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732397974613750689864779649819272377283212599581694999882396317843665331 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH3)) = N3.frac (2732397974613750689864779649819272377283212599581694999882396317843665331) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732397974613750689864779649819272377283212599581694999882396317843665331 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732397974613750689864779649819272377283212599581694999882396317843665331 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH3)) = q11EdgeS004G026082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P05AtanDown ^ 2) 2 3 q11EdgeS004G026082P05AtanH3 q11EdgeS004G026082P05AtanH2 q11EdgeS004G026082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_41093976c315fc5d : q11EdgeS004G026082P05AtanH1 = N3.frac (1376416917799417655513256707279393148282150223247074298383719747991046159940118957339946476283309) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanH1_exact : hsum (-q11EdgeS004G026082P05AtanDown ^ 2) 1 5 = q11EdgeS004G026082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10363695601 : Int) * (10363695601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05AtanDown ^ 2) = (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) := pow_two q11EdgeS004G026082P05AtanDown
  have hBridge8 : (q11EdgeS004G026082P05AtanDown ^ 2) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P05AtanDown ^ 2)) = N3.frac (-107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P05AtanH1 = N3.frac (1376416917799417655513256707279393148282150223247074298383719747991046159940118957339946476283309) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_41093976c315fc5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P05AtanH2 = N3.frac (2732397974613750689864779649819272377283212599581694999882396317843665331) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a71cc5028a56841c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-107406186510186751201 : Int) * (2732397974613750689864779649819272377283212599581694999882396317843665331 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-293476446481421030409626775200988082874175928112057246209413300618897691934522167040806312531 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH2) = N3.frac (-293476446481421030409626775200988082874175928112057246209413300618897691934522167040806312531) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-293476446481421030409626775200988082874175928112057246209413300618897691934522167040806312531 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1376416917799417655513256707279393148282150223247074298383719747991046159940118957339946476283309 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH2)) = N3.frac (1376416917799417655513256707279393148282150223247074298383719747991046159940118957339946476283309) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1376416917799417655513256707279393148282150223247074298383719747991046159940118957339946476283309 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1376416917799417655513256707279393148282150223247074298383719747991046159940118957339946476283309 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH2)) = q11EdgeS004G026082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P05AtanDown ^ 2) 1 4 q11EdgeS004G026082P05AtanH2 q11EdgeS004G026082P05AtanH1 q11EdgeS004G026082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d1e570e91968a6d9 : q11EdgeS004G026082P05AtanH0 = N3.frac (1248107720609588160806010070833345858664800625643250444178056852042459209827345299717232698674745659019930291516947926771) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanH0_exact : hsum (-q11EdgeS004G026082P05AtanDown ^ 2) 0 6 = q11EdgeS004G026082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10363695601 : Int) * (10363695601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P05AtanDown ^ 2) = (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) := pow_two q11EdgeS004G026082P05AtanDown
  have hBridge8 : (q11EdgeS004G026082P05AtanDown ^ 2) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P05AtanDown ^ 2)) = N3.frac (-107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P05AtanH0 = N3.frac (1248107720609588160806010070833345858664800625643250444178056852042459209827345299717232698674745659019930291516947926771) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1e570e91968a6d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P05AtanH1 = N3.frac (1376416917799417655513256707279393148282150223247074298383719747991046159940118957339946476283309) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_41093976c315fc5d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-107406186510186751201 : Int) * (1376416917799417655513256707279393148282150223247074298383719747991046159940118957339946476283309 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-147835692188940638989919539203826680125514445094906262545083004045255893686332452371256280008468480823683215972004109 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH1) = N3.frac (-147835692188940638989919539203826680125514445094906262545083004045255893686332452371256280008468480823683215972004109) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-147835692188940638989919539203826680125514445094906262545083004045255893686332452371256280008468480823683215972004109 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1248107720609588160806010070833345858664800625643250444178056852042459209827345299717232698674745659019930291516947926771 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH1)) = N3.frac (1248107720609588160806010070833345858664800625643250444178056852042459209827345299717232698674745659019930291516947926771) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1248107720609588160806010070833345858664800625643250444178056852042459209827345299717232698674745659019930291516947926771 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1248107720609588160806010070833345858664800625643250444178056852042459209827345299717232698674745659019930291516947926771 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P05AtanDown ^ 2)) * q11EdgeS004G026082P05AtanH1)) = q11EdgeS004G026082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P05AtanDown ^ 2) 0 5 q11EdgeS004G026082P05AtanH1 q11EdgeS004G026082P05AtanH0 q11EdgeS004G026082P05AtanH1_exact hBridge33
theorem q11EdgeS004G026082P05AtanP0_exact : (q11EdgeS004G026082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G026082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_03c6cebabfade677 : q11EdgeS004G026082P05AtanP1 = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanP1_exact : (q11EdgeS004G026082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G026082P05AtanP1 = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_03c6cebabfade677
  have hBridge2 : q11EdgeS004G026082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10363695601 : Int) * (10363695601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P05AtanDown ^ 2) = (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) := pow_two q11EdgeS004G026082P05AtanDown
  have hBridge10 : (q11EdgeS004G026082P05AtanDown ^ 2) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (107406186510186751201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P05AtanP0 * (q11EdgeS004G026082P05AtanDown ^ 2)) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107406186510186751201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (107406186510186751201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P05AtanP0 * (q11EdgeS004G026082P05AtanDown ^ 2)) = q11EdgeS004G026082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P05AtanDown ^ 2) 0 q11EdgeS004G026082P05AtanP0 q11EdgeS004G026082P05AtanP1 q11EdgeS004G026082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f6ed04c9f95fec85 : q11EdgeS004G026082P05AtanP2 = N3.frac (11536088900661022448751179873031074942401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanP2_exact : (q11EdgeS004G026082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G026082P05AtanP2 = N3.frac (11536088900661022448751179873031074942401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f6ed04c9f95fec85
  have hBridge2 : q11EdgeS004G026082P05AtanP1 = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_03c6cebabfade677
  have hBridge3 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10363695601 : Int) * (10363695601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P05AtanDown ^ 2) = (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) := pow_two q11EdgeS004G026082P05AtanDown
  have hBridge10 : (q11EdgeS004G026082P05AtanDown ^ 2) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107406186510186751201 : Int) * (107406186510186751201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11536088900661022448751179873031074942401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P05AtanP1 * (q11EdgeS004G026082P05AtanDown ^ 2)) = N3.frac (11536088900661022448751179873031074942401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11536088900661022448751179873031074942401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11536088900661022448751179873031074942401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P05AtanP1 * (q11EdgeS004G026082P05AtanDown ^ 2)) = q11EdgeS004G026082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P05AtanDown ^ 2) 1 q11EdgeS004G026082P05AtanP1 q11EdgeS004G026082P05AtanP2 q11EdgeS004G026082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4327f1c1d040d732 : q11EdgeS004G026082P05AtanP3 = N3.frac (1239047316062493017874907357661525998080764893966324392573601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanP3_exact : (q11EdgeS004G026082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G026082P05AtanP3 = N3.frac (1239047316062493017874907357661525998080764893966324392573601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4327f1c1d040d732
  have hBridge2 : q11EdgeS004G026082P05AtanP2 = N3.frac (11536088900661022448751179873031074942401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f6ed04c9f95fec85
  have hBridge3 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10363695601 : Int) * (10363695601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P05AtanDown ^ 2) = (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) := pow_two q11EdgeS004G026082P05AtanDown
  have hBridge10 : (q11EdgeS004G026082P05AtanDown ^ 2) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11536088900661022448751179873031074942401 : Int) * (107406186510186751201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1239047316062493017874907357661525998080764893966324392573601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P05AtanP2 * (q11EdgeS004G026082P05AtanDown ^ 2)) = N3.frac (1239047316062493017874907357661525998080764893966324392573601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1239047316062493017874907357661525998080764893966324392573601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1239047316062493017874907357661525998080764893966324392573601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P05AtanP2 * (q11EdgeS004G026082P05AtanDown ^ 2)) = q11EdgeS004G026082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P05AtanDown ^ 2) 2 q11EdgeS004G026082P05AtanP2 q11EdgeS004G026082P05AtanP3 q11EdgeS004G026082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_046136a10d3bb54c : q11EdgeS004G026082P05AtanP4 = N3.frac (133081347123954437467815560668107392217883562776441717906869496642191225467644801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanP4_exact : (q11EdgeS004G026082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G026082P05AtanP4 = N3.frac (133081347123954437467815560668107392217883562776441717906869496642191225467644801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_046136a10d3bb54c
  have hBridge2 : q11EdgeS004G026082P05AtanP3 = N3.frac (1239047316062493017874907357661525998080764893966324392573601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4327f1c1d040d732
  have hBridge3 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10363695601 : Int) * (10363695601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P05AtanDown ^ 2) = (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) := pow_two q11EdgeS004G026082P05AtanDown
  have hBridge10 : (q11EdgeS004G026082P05AtanDown ^ 2) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1239047316062493017874907357661525998080764893966324392573601 : Int) * (107406186510186751201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (133081347123954437467815560668107392217883562776441717906869496642191225467644801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P05AtanP3 * (q11EdgeS004G026082P05AtanDown ^ 2)) = N3.frac (133081347123954437467815560668107392217883562776441717906869496642191225467644801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133081347123954437467815560668107392217883562776441717906869496642191225467644801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (133081347123954437467815560668107392217883562776441717906869496642191225467644801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P05AtanP3 * (q11EdgeS004G026082P05AtanDown ^ 2)) = q11EdgeS004G026082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P05AtanDown ^ 2) 3 q11EdgeS004G026082P05AtanP3 q11EdgeS004G026082P05AtanP4 q11EdgeS004G026082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce497a5d20bf4d9c : q11EdgeS004G026082P05AtanP5 = N3.frac (14293759990222355500816426618465356732064981918923460396676691351906620582311514145265578963228156001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanP5_exact : (q11EdgeS004G026082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G026082P05AtanP5 = N3.frac (14293759990222355500816426618465356732064981918923460396676691351906620582311514145265578963228156001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ce497a5d20bf4d9c
  have hBridge2 : q11EdgeS004G026082P05AtanP4 = N3.frac (133081347123954437467815560668107392217883562776441717906869496642191225467644801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_046136a10d3bb54c
  have hBridge3 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10363695601 : Int) * (10363695601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P05AtanDown ^ 2) = (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) := pow_two q11EdgeS004G026082P05AtanDown
  have hBridge10 : (q11EdgeS004G026082P05AtanDown ^ 2) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133081347123954437467815560668107392217883562776441717906869496642191225467644801 : Int) * (107406186510186751201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (14293759990222355500816426618465356732064981918923460396676691351906620582311514145265578963228156001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P05AtanP4 * (q11EdgeS004G026082P05AtanDown ^ 2)) = N3.frac (14293759990222355500816426618465356732064981918923460396676691351906620582311514145265578963228156001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14293759990222355500816426618465356732064981918923460396676691351906620582311514145265578963228156001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (14293759990222355500816426618465356732064981918923460396676691351906620582311514145265578963228156001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P05AtanP4 * (q11EdgeS004G026082P05AtanDown ^ 2)) = q11EdgeS004G026082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P05AtanDown ^ 2) 4 q11EdgeS004G026082P05AtanP4 q11EdgeS004G026082P05AtanP5 q11EdgeS004G026082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_70ad997a73bb3821 : q11EdgeS004G026082P05AtanP6 = N3.frac (1535238251441667468137193347801445139289382319570277456363457536368741842886230170240496002230372590462124939480202107201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanP6_exact : (q11EdgeS004G026082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G026082P05AtanP6 = N3.frac (1535238251441667468137193347801445139289382319570277456363457536368741842886230170240496002230372590462124939480202107201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_70ad997a73bb3821
  have hBridge2 : q11EdgeS004G026082P05AtanP5 = N3.frac (14293759990222355500816426618465356732064981918923460396676691351906620582311514145265578963228156001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ce497a5d20bf4d9c
  have hBridge3 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10363695601 : Int) * (10363695601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107406186510186751201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P05AtanDown ^ 2) = (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanDown) := pow_two q11EdgeS004G026082P05AtanDown
  have hBridge10 : (q11EdgeS004G026082P05AtanDown ^ 2) = N3.frac (107406186510186751201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14293759990222355500816426618465356732064981918923460396676691351906620582311514145265578963228156001 : Int) * (107406186510186751201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1535238251441667468137193347801445139289382319570277456363457536368741842886230170240496002230372590462124939480202107201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P05AtanP5 * (q11EdgeS004G026082P05AtanDown ^ 2)) = N3.frac (1535238251441667468137193347801445139289382319570277456363457536368741842886230170240496002230372590462124939480202107201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1535238251441667468137193347801445139289382319570277456363457536368741842886230170240496002230372590462124939480202107201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1535238251441667468137193347801445139289382319570277456363457536368741842886230170240496002230372590462124939480202107201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P05AtanP5 * (q11EdgeS004G026082P05AtanDown ^ 2)) = q11EdgeS004G026082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P05AtanDown ^ 2) 5 q11EdgeS004G026082P05AtanP5 q11EdgeS004G026082P05AtanP6 q11EdgeS004G026082P05AtanP5_exact hBridge19
def q11EdgeS004G026082P05AtanSeries : QI := ⟨((50821763670973549427211754649944123776898034279987102737409291555564635923320612144348456961812142564480883603231547213801435799312137747909358174205233217 : Rat) / (6435 * 2 ^ 507)), ((50821763673425753030899797545294951360131756826578412440637602650338186749780129280672969630573515589566325284664356509490831102120060401718395391109117887 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS004G026082P05AtanShifted : QI := ⟨((170311586964414236382480640862933854681123643034599561464921651110780205565164512172818760266823967265601471592277092204581886872439689503902095408616337031609551232936561 : Rat) / (613689422607421875 * 2 ^ 507)), ((170311586964648096742281386757486345079409145147567459506925865856803221773075156186261556607211690746059892688228154410073089956125575060418543361533016371070893628872079 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G026082P05AtanPositive : QI := ⟨((233590704093884564564445884236260140288361376858778916014275695364468701256094445735624010282086009998336675845495567241891007690702900375670738376375307850181284798376561 : Rat) / (613689422607421875 * 2 ^ 507)), ((233590704094118424925532291053774768927219075974864831667639412769566859182774924951318919719389265751785443806932297980784673897701826035760447623595745277063169740395919 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G026082P05AtanValue : QI := ⟨((998846938195 : Rat) / 1099511627776), ((998846938197 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dc7c0b9f6bdbac3a : q11EdgeS004G026082P05AtanSeries.lo = N3.frac (50821763670973549427211754649944123776898034279987102737409291555564635923320612144348456961812142564480883603231547213801435799312137747909358174205233217) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20115e19da4b1612 : q11EdgeS004G026082P05AtanSeries.hi = N3.frac (50821763673425753030899797545294951360131756826578412440637602650338186749780129280672969630573515589566325284664356509490831102120060401718395391109117887) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanSeries_exact : atser q11EdgeS004G026082P05AtanRatio = q11EdgeS004G026082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082P05AtanRatio q11EdgeS004G026082P05AtanDown q11EdgeS004G026082P05AtanUp q11EdgeS004G026082P05AtanH0 q11EdgeS004G026082P05AtanP6 q11EdgeS004G026082P05AtanSeries
    q11EdgeS004G026082P05AtanDown_exact q11EdgeS004G026082P05AtanUp_exact q11EdgeS004G026082P05AtanH0_exact q11EdgeS004G026082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P05AtanDown = N3.frac (10363695601) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G026082P05AtanUp = N3.frac (20727391203) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082P05AtanH0 = N3.frac (1248107720609588160806010070833345858664800625643250444178056852042459209827345299717232698674745659019930291516947926771) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1e570e91968a6d9
  have hBridge7 : q11EdgeS004G026082P05AtanP6 = N3.frac (1535238251441667468137193347801445139289382319570277456363457536368741842886230170240496002230372590462124939480202107201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_70ad997a73bb3821
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10363695601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10363695601 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G026082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (10363695601 : Int) * (1248107720609588160806010070833345858664800625643250444178056852042459209827345299717232698674745659019930291516947926771 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (12935008493655725860566927185457244879555961977521002423669423858240342378109594452187511063148820116178697533520840845622682834371 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanH0) = N3.frac (12935008493655725860566927185457244879555961977521002423669423858240342378109594452187511063148820116178697533520840845622682834371) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10363695601 : Int) * (1535238251441667468137193347801445139289382319570277456363457536368741842886230170240496002230372590462124939480202107201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (15910741912952941047638238363096300011496203811337660684863434326815027351024656758794909530372998604363298792403361804989934122801 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanP6) = N3.frac (15910741912952941047638238363096300011496203811337660684863434326815027351024656758794909530372998604363298792403361804989934122801) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15910741912952941047638238363096300011496203811337660684863434326815027351024656758794909530372998604363298792403361804989934122801 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (15910741912952941047638238363096300011496203811337660684863434326815027351024656758794909530372998604363298792403361804989934122801 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanP6) / (13 : Rat)) = N3.frac (15910741912952941047638238363096300011496203811337660684863434326815027351024656758794909530372998604363298792403361804989934122801) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((12935008493655725860566927185457244879555961977521002423669423858240342378109594452187511063148820116178697533520840845622682834371 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (15910741912952941047638238363096300011496203811337660684863434326815027351024656758794909530372998604363298792403361804989934122801 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (50821763670973549427211754649944123776898034279987102737409291555564635923320612144348456961812142564480883603231547213801435799312137747909358174205233217 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanH0) - ((q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanP6) / (13 : Rat))) = N3.frac (50821763670973549427211754649944123776898034279987102737409291555564635923320612144348456961812142564480883603231547213801435799312137747909358174205233217) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((12935008493655725860566927185457244879555961977521002423669423858240342378109594452187511063148820116178697533520840845622682834371 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (15910741912952941047638238363096300011496203811337660684863434326815027351024656758794909530372998604363298792403361804989934122801 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (50821763670973549427227506284437947188535196135966568074420672797337860207398626944332003838889656974672090563666616482419755465116617076096298208986806207 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanH0) + ((q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanP6) / (13 : Rat))) = N3.frac (50821763670973549427227506284437947188535196135966568074420672797337860207398626944332003838889656974672090563666616482419755465116617076096298208986806207) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20727391203 : Int) * 549755813888 - (10363695601 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G026082P05AtanUp - q11EdgeS004G026082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((50821763670973549427227506284437947188535196135966568074420672797337860207398626944332003838889656974672090563666616482419755465116617076096298208986806207 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (50821763673425753030899797545294951360131756826578412440637602650338186749780129280672969630573515589566325284664356509490831102120060401718395391109117887 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanH0) + ((q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P05AtanUp - q11EdgeS004G026082P05AtanDown)) = N3.frac (50821763673425753030899797545294951360131756826578412440637602650338186749780129280672969630573515589566325284664356509490831102120060401718395391109117887) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G026082P05AtanSeries.lo = N3.frac (50821763670973549427211754649944123776898034279987102737409291555564635923320612144348456961812142564480883603231547213801435799312137747909358174205233217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc7c0b9f6bdbac3a
  have hBridge52 : q11EdgeS004G026082P05AtanSeries.hi = N3.frac (50821763673425753030899797545294951360131756826578412440637602650338186749780129280672969630573515589566325284664356509490831102120060401718395391109117887) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20115e19da4b1612
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (50821763670973549427211754649944123776898034279987102737409291555564635923320612144348456961812142564480883603231547213801435799312137747909358174205233217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (50821763670973549427211754649944123776898034279987102737409291555564635923320612144348456961812142564480883603231547213801435799312137747909358174205233217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanH0) - ((q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanP6) / (13 : Rat))) = q11EdgeS004G026082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (50821763673425753030899797545294951360131756826578412440637602650338186749780129280672969630573515589566325284664356509490831102120060401718395391109117887 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (50821763673425753030899797545294951360131756826578412440637602650338186749780129280672969630573515589566325284664356509490831102120060401718395391109117887 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanH0) + ((q11EdgeS004G026082P05AtanDown * q11EdgeS004G026082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P05AtanUp - q11EdgeS004G026082P05AtanDown)) = q11EdgeS004G026082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5a7b5b2b72cfdb7c : q11EdgeS004G026082P05AtanShifted.lo = N3.frac (170311586964414236382480640862933854681123643034599561464921651110780205565164512172818760266823967265601471592277092204581886872439689503902095408616337031609551232936561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_750a5c1ca8171415 : q11EdgeS004G026082P05AtanShifted.hi = N3.frac (170311586964648096742281386757486345079409145147567459506925865856803221773075156186261556607211690746059892688228154410073089956125575060418543361533016371070893628872079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanShifted_exact : atanS q11EdgeS004G026082P05AtanReduced = q11EdgeS004G026082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082P05AtanReduced q11EdgeS004G026082P05AtanRatio q11EdgeS004G026082P05AtanIndex q11EdgeS004G026082P05AtanSeries q11EdgeS004G026082P05AtanShifted
    q11EdgeS004G026082P05AtanIndex_exact q11EdgeS004G026082P05AtanRatio_exact q11EdgeS004G026082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082P05AtanSeries.lo = N3.frac (50821763670973549427211754649944123776898034279987102737409291555564635923320612144348456961812142564480883603231547213801435799312137747909358174205233217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc7c0b9f6bdbac3a
  have hBridge9 : q11EdgeS004G026082P05AtanSeries.hi = N3.frac (50821763673425753030899797545294951360131756826578412440637602650338186749780129280672969630573515589566325284664356509490831102120060401718395391109117887) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20115e19da4b1612
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (50821763670973549427211754649944123776898034279987102737409291555564635923320612144348456961812142564480883603231547213801435799312137747909358174205233217 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (170311586964414236382480640862933854681123643034599561464921651110780205565164512172818760266823967265601471592277092204581886872439689503902095408616337031609551232936561 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G026082P05AtanSeries.lo) = N3.frac (170311586964414236382480640862933854681123643034599561464921651110780205565164512172818760266823967265601471592277092204581886872439689503902095408616337031609551232936561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (50821763673425753030899797545294951360131756826578412440637602650338186749780129280672969630573515589566325284664356509490831102120060401718395391109117887 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (170311586964648096742281386757486345079409145147567459506925865856803221773075156186261556607211690746059892688228154410073089956125575060418543361533016371070893628872079 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G026082P05AtanSeries.hi) = N3.frac (170311586964648096742281386757486345079409145147567459506925865856803221773075156186261556607211690746059892688228154410073089956125575060418543361533016371070893628872079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082P05AtanShifted.lo = N3.frac (170311586964414236382480640862933854681123643034599561464921651110780205565164512172818760266823967265601471592277092204581886872439689503902095408616337031609551232936561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a7b5b2b72cfdb7c
  have hBridge21 : q11EdgeS004G026082P05AtanShifted.hi = N3.frac (170311586964648096742281386757486345079409145147567459506925865856803221773075156186261556607211690746059892688228154410073089956125575060418543361533016371070893628872079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_750a5c1ca8171415
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (170311586964414236382480640862933854681123643034599561464921651110780205565164512172818760266823967265601471592277092204581886872439689503902095408616337031609551232936561 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (170311586964414236382480640862933854681123643034599561464921651110780205565164512172818760266823967265601471592277092204581886872439689503902095408616337031609551232936561 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G026082P05AtanSeries.lo) = q11EdgeS004G026082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (170311586964648096742281386757486345079409145147567459506925865856803221773075156186261556607211690746059892688228154410073089956125575060418543361533016371070893628872079 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (170311586964648096742281386757486345079409145147567459506925865856803221773075156186261556607211690746059892688228154410073089956125575060418543361533016371070893628872079 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G026082P05AtanSeries.hi) = q11EdgeS004G026082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9659b68b8743afba : q11EdgeS004G026082P05AtanPositive.lo = N3.frac (233590704093884564564445884236260140288361376858778916014275695364468701256094445735624010282086009998336675845495567241891007690702900375670738376375307850181284798376561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab889a145bc807be : q11EdgeS004G026082P05AtanPositive.hi = N3.frac (233590704094118424925532291053774768927219075974864831667639412769566859182774924951318919719389265751785443806932297980784673897701826035760447623595745277063169740395919) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G026082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P05AtanPositive_exact : atanP q11EdgeS004G026082P05AtanMagnitude = q11EdgeS004G026082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082P05AtanMagnitude q11EdgeS004G026082P05AtanReduced q11EdgeS004G026082P05AtanShifted q11EdgeS004G026082P05AtanPositive
    q11EdgeS004G026082P05AtanReduced_exact q11EdgeS004G026082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P05AtanMagnitude = N3.frac (3308035519855514752453) (2579863545575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2579863545575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2579863545574999999999 rfl
  have hInt7 : (1 : Int) * 2579863545575000000000 < (3308035519855514752453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728171974280514752452 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G026082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G026082P05AtanShifted.lo = N3.frac (170311586964414236382480640862933854681123643034599561464921651110780205565164512172818760266823967265601471592277092204581886872439689503902095408616337031609551232936561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a7b5b2b72cfdb7c
  have hBridge24 : q11EdgeS004G026082P05AtanShifted.hi = N3.frac (170311586964648096742281386757486345079409145147567459506925865856803221773075156186261556607211690746059892688228154410073089956125575060418543361533016371070893628872079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_750a5c1ca8171415
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (170311586964648096742281386757486345079409145147567459506925865856803221773075156186261556607211690746059892688228154410073089956125575060418543361533016371070893628872079 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (233590704093884564564445884236260140288361376858778916014275695364468701256094445735624010282086009998336675845495567241891007690702900375670738376375307850181284798376561 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P05AtanShifted.hi) = N3.frac (233590704093884564564445884236260140288361376858778916014275695364468701256094445735624010282086009998336675845495567241891007690702900375670738376375307850181284798376561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (170311586964414236382480640862933854681123643034599561464921651110780205565164512172818760266823967265601471592277092204581886872439689503902095408616337031609551232936561 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (233590704094118424925532291053774768927219075974864831667639412769566859182774924951318919719389265751785443806932297980784673897701826035760447623595745277063169740395919 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P05AtanShifted.lo) = N3.frac (233590704094118424925532291053774768927219075974864831667639412769566859182774924951318919719389265751785443806932297980784673897701826035760447623595745277063169740395919) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G026082P05AtanPositive.lo = N3.frac (233590704093884564564445884236260140288361376858778916014275695364468701256094445735624010282086009998336675845495567241891007690702900375670738376375307850181284798376561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9659b68b8743afba
  have hBridge46 : q11EdgeS004G026082P05AtanPositive.hi = N3.frac (233590704094118424925532291053774768927219075974864831667639412769566859182774924951318919719389265751785443806932297980784673897701826035760447623595745277063169740395919) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab889a145bc807be
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (233590704093884564564445884236260140288361376858778916014275695364468701256094445735624010282086009998336675845495567241891007690702900375670738376375307850181284798376561 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (233590704093884564564445884236260140288361376858778916014275695364468701256094445735624010282086009998336675845495567241891007690702900375670738376375307850181284798376561 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P05AtanShifted.hi) = q11EdgeS004G026082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (233590704094118424925532291053774768927219075974864831667639412769566859182774924951318919719389265751785443806932297980784673897701826035760447623595745277063169740395919 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (233590704094118424925532291053774768927219075974864831667639412769566859182774924951318919719389265751785443806932297980784673897701826035760447623595745277063169740395919 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P05AtanShifted.lo) = q11EdgeS004G026082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G026082P05AtanValue_exact : atanI q11EdgeS004G026082P05AtanArgument = q11EdgeS004G026082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082P05AtanArgument q11EdgeS004G026082P05AtanMagnitude q11EdgeS004G026082P05AtanPositive q11EdgeS004G026082P05AtanValue
    q11EdgeS004G026082P05AtanMagnitude_exact q11EdgeS004G026082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P05AtanArgument = N3.frac (3308035519855514752453) (2579863545575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2579863545575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2579863545574999999999 rfl
  have hInt7 : (0 : Int) * 2579863545575000000000 ≤ (3308035519855514752453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3308035519855514752453 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P05AtanPositive.lo = N3.frac (233590704093884564564445884236260140288361376858778916014275695364468701256094445735624010282086009998336675845495567241891007690702900375670738376375307850181284798376561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9659b68b8743afba
  have hBridge10 : q11EdgeS004G026082P05AtanPositive.hi = N3.frac (233590704094118424925532291053774768927219075974864831667639412769566859182774924951318919719389265751785443806932297980784673897701826035760447623595745277063169740395919) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab889a145bc807be
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (998846938195 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (233590704093884564564445884236260140288361376858778916014275695364468701256094445735624010282086009998336675845495567241891007690702900375670738376375307850181284798376561 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 71054410122202350316693542136999010691336376773133124970932246905317988145084620090242537766894232836325821244500065179368753262481959705591723392175585354056547314958336 rfl
  have hInt13 : (233590704093884564564445884236260140288361376858778916014275695364468701256094445735624010282086009998336675845495567241891007690702900375670738376375307850181284798376561 : Int) * 1099511627776 < ((998846938195 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 186077774470225297797745858486604511580564155041895218783034793545104631238021834507826835330239473844166803418107955535283505598269657778516785824592414645943452685041663 rfl
  have hBridge14 : (rdn q11EdgeS004G026082P05AtanPositive.lo) = N3.frac (998846938195) 1099511627776 := root129_rdn_cert (998846938195 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((998846938197 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (233590704094118424925532291053774768927219075974864831667639412769566859182774924951318919719389265751785443806932297980784673897701826035760447623595745277063169740395919 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71054411820172989914707262915971488777097350855484275074903629478466331454423847898380113888652713256850206938682209098509010810181834819385972901061878040904242397446143 rfl
  have hInt17 : (233590704094118424925532291053774768927219075974864831667639412769566859182774924951318919719389265751785443806932297980784673897701826035760447623595745277063169740395919 : Int) * 1099511627776 ≤ (998846938197 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 186077772772254658199732137707632033494803180959544068679063410971956287928682606699689259208480993423642417723925811616143248050569782664722536315706121959095757602553856 rfl
  have hBridge18 : (rup q11EdgeS004G026082P05AtanPositive.hi) = N3.frac (998846938197) 1099511627776 := root129_rup_cert (998846938197 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082P05AtanValue.lo = N3.frac (998846938195) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G026082P05AtanValue.hi = N3.frac (998846938197) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998846938195 : Int) * 1099511627776 = (998846938195 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082P05AtanPositive.lo) = q11EdgeS004G026082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (998846938197 : Int) * 1099511627776 = (998846938197 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082P05AtanPositive.hi) = q11EdgeS004G026082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082P05 : EV := ⟨⟨((49855270687 : Rat) / 1099511627776), ((49855270691 : Rat) / 1099511627776)⟩, ⟨((91465385469 : Rat) / 274877906944), ((365861541877 : Rat) / 1099511627776)⟩, ⟨((998846938195 : Rat) / 1099511627776), ((998846938197 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G026082P05AtU_exact : edge q11EdgeS004G026082P05U q11EdgeS004G026082Y = q11EdgeS004G026082P05 := by
  refine q11Edge082_exact q11EdgeS004G026082P05U q11EdgeS004G026082Y q11EdgeS004G026082P05LogArgument q11EdgeS004G026082P05AtanArgument q11EdgeS004G026082P05LogValue q11EdgeS004G026082P05AtanValue q11EdgeS004G026082P05
    q11EdgeS004G026082P05LogArgument_exact q11EdgeS004G026082P05AtanArgument_exact q11EdgeS004G026082P05LogValue_exact q11EdgeS004G026082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P05U = N3.frac (3308035519855514752453) (3007671166742572422500) := rfl
  have hBridge5 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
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
  have hInt17 : 0 < (3007671166742572422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007671166742572422499 rfl
  have hInt18 : (0 : Int) * 3007671166742572422500 ≤ (3308035519855514752453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3308035519855514752453 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082P05LogValue.lo = N3.frac (91465385469) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G026082P05LogValue.hi = N3.frac (365861541877) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (91465385469 : Int) * (274877906944 : Int) = (91465385469 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.lo) = N3.frac (91465385469) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (365861541877 : Int) * (1099511627776 : Int) = (365861541877 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.hi) = N3.frac (365861541877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082P05AtanValue.lo = N3.frac (998846938195) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G026082P05AtanValue.hi = N3.frac (998846938197) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((91465385469 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-183412521475 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.lo) - (1 : Rat)) = N3.frac (-183412521475) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (33069694203600669198205426073600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3308035519855514752453 : Int) * (-183412521475 : Int) * (33069694203600669198205426073600 : Int) = (-24269405433022495537258606857127 : Int) * 3007671166742572422500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.lo) - (1 : Rat))) = N3.frac (-24269405433022495537258606857127) (33069694203600669198205426073600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (998846938195 : Int) * (10334279438625209124439195648 : Int) = (8052777510807767471053515625 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082P05AtanValue.lo) = N3.frac (8052777510807767471053515625) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (33069694203600669198205426073600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (33069694203600669198205426073600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-24269405433022495537258606857127 : Int) * 10334279438625209124439195648 + (8052777510807767471053515625 : Int) * 33069694203600669198205426073600) * (33069694203600669198205426073600 : Int) = (1499482601562360370112643142873 : Int) * 33069694203600669198205426073600 * 10334279438625209124439195648 := rfl
  have hBridge57 : ((q11EdgeS004G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P05AtanValue.lo)) = N3.frac (1499482601562360370112643142873) (33069694203600669198205426073600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((365861541877 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-733650085899 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.hi) - (1 : Rat)) = N3.frac (-733650085899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3306969420360066919820542607360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3308035519855514752453 : Int) * (-733650085899 : Int) * (3306969420360066919820542607360000 : Int) = (-2426940543298941518206005170960247 : Int) * 3007671166742572422500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2426940543298941518206005170960247) (3306969420360066919820542607360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (998846938197 : Int) * (10334279438625209124439195648 : Int) = (8052777510823891618213359375 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082P05AtanValue.hi) = N3.frac (8052777510823891618213359375) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3306969420360066919820542607360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3306969420360066919820542607360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2426940543298941518206005170960247 : Int) * 10334279438625209124439195648 + (8052777510823891618213359375 : Int) * 3306969420360066919820542607360000) * (3306969420360066919820542607360000 : Int) = (149948260164703799622269829039753 : Int) * 3306969420360066919820542607360000 * 10334279438625209124439195648 := rfl
  have hBridge77 : ((q11EdgeS004G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P05AtanValue.hi)) = N3.frac (149948260164703799622269829039753) (3306969420360066919820542607360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (33069694203600669198205426073600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (49855270687 : Int) * 33069694203600669198205426073600 ≤ (1499482601562360370112643142873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8795838384391310966601178677248 rfl
  have hInt80 : (1499482601562360370112643142873 : Int) * 1099511627776 < ((49855270687 : Int)+1) * 33069694203600669198205426073600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24273855819209358231604247396351 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P05AtanValue.lo))) = N3.frac (49855270687) 1099511627776 := root129_rdn_cert (49855270687 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3306969420360066919820542607360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((49855270691 : Int)-1) * 3306969420360066919820542607360000 < (149948260164703799622269829039753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269079029406355754780869764579327 rfl
  have hInt84 : (149948260164703799622269829039753 : Int) * 1099511627776 ≤ (49855270691 : Int) * 3306969420360066919820542607360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3037890390953711165039672842780672 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P05AtanValue.hi))) = N3.frac (49855270691) 1099511627776 := root129_rup_cert (49855270691 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082P05.g.lo = N3.frac (49855270687) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (49855270687 : Int) * 1099511627776 = (49855270687 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P05AtanValue.lo))) = q11EdgeS004G026082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082P05.g.hi = N3.frac (49855270691) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (49855270691 : Int) * 1099511627776 = (49855270691 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P05AtanValue.hi))) = q11EdgeS004G026082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082P05.l.lo = N3.frac (91465385469) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (91465385469 : Int) * 274877906944 = (91465385469 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.lo) = q11EdgeS004G026082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082P05.l.hi = N3.frac (365861541877) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (365861541877 : Int) * 1099511627776 = (365861541877 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P05LogValue.hi) = q11EdgeS004G026082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082P05.a.lo = N3.frac (998846938195) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (998846938195 : Int) * 1099511627776 = (998846938195 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G026082P05AtanValue.lo = q11EdgeS004G026082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082P05.a.hi = N3.frac (998846938197) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (998846938197 : Int) * 1099511627776 = (998846938197 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G026082P05AtanValue.hi = q11EdgeS004G026082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082P05_exact : edge (q11EdgeS004G026082X - pinnedEdge 5) q11EdgeS004G026082Y = q11EdgeS004G026082P05 := by
  rw [q11EdgeS004G026082P05U_exact]
  exact q11EdgeS004G026082P05AtU_exact

end Li2Lean.P0.Q11Data
end
