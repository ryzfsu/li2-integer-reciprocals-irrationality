/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G006.Coordinates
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
def q11EdgeS002G006082P05U : Rat := ((954296368406028789797 : Rat) / 627759102218075702500)
def q11EdgeS002G006082P05LogArgument : Rat := ((919724688716566767653440742736016411301209 : Rat) / 394081490417644418386395322020868506250000)
def q11EdgeS002G006082P05AtanArgument : Rat := ((954296368406028789797 : Rat) / 95095372987500000000)
theorem q11EdgeS002G006082P05U_exact : q11EdgeS002G006082X - pinnedEdge 5 = q11EdgeS002G006082P05U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 32 - (28 : Int) * 1255518204436151405000) * (627759102218075702500 : Int) = (954296368406028789797 : Int) * 1255518204436151405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G006082X - pinnedEdge 5) = N3.frac (954296368406028789797) (627759102218075702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082P05U = N3.frac (954296368406028789797) (627759102218075702500) := rfl
  have hInt9 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (954296368406028789797 : Int) * 627759102218075702500 = (954296368406028789797 : Int) * 627759102218075702500 := rfl
  have hBridge12 : (q11EdgeS002G006082X - pinnedEdge 5) = q11EdgeS002G006082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082P05LogArgument_exact : q11EdgeS002G006082P05U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082P05LogArgument := by
  have hBridge1 : q11EdgeS002G006082P05U = N3.frac (954296368406028789797) (627759102218075702500) := rfl
  have hInt2 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954296368406028789797 : Int) * (954296368406028789797 : Int) * (394081490417644418386395322020868506250000 : Int) = (910681558752935022978284492736016411301209 : Int) * 627759102218075702500 * 627759102218075702500 := rfl
  have hBridge6 : (q11EdgeS002G006082P05U * q11EdgeS002G006082P05U) = N3.frac (910681558752935022978284492736016411301209) (394081490417644418386395322020868506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05U ^ 2) = (q11EdgeS002G006082P05U * q11EdgeS002G006082P05U) := pow_two q11EdgeS002G006082P05U
  have hBridge8 : (q11EdgeS002G006082P05U ^ 2) = N3.frac (910681558752935022978284492736016411301209) (394081490417644418386395322020868506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt10 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38038149195000000 : Int) * (38038149195000000 : Int) * (63053038466823106941823251523338961 : Int) = (1446900794181079148025000000000000 : Int) * 251103640887230281 * 251103640887230281 := rfl
  have hBridge14 : (q11EdgeS002G006082Y * q11EdgeS002G006082Y) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G006082Y ^ 2) = (q11EdgeS002G006082Y * q11EdgeS002G006082Y) := pow_two q11EdgeS002G006082Y
  have hBridge16 : (q11EdgeS002G006082Y ^ 2) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := hBridge15.trans hBridge14
  have hInt17 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((910681558752935022978284492736016411301209 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 394081490417644418386395322020868506250000) * (394081490417644418386395322020868506250000 : Int) = (919724688716566767653440742736016411301209 : Int) * 394081490417644418386395322020868506250000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082P05U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (919724688716566767653440742736016411301209) (394081490417644418386395322020868506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082P05LogArgument = N3.frac (919724688716566767653440742736016411301209) (394081490417644418386395322020868506250000) := rfl
  have hInt23 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (919724688716566767653440742736016411301209 : Int) * 394081490417644418386395322020868506250000 = (919724688716566767653440742736016411301209 : Int) * 394081490417644418386395322020868506250000 := rfl
  have hBridge26 : ((q11EdgeS002G006082P05U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082P05AtanArgument_exact : q11EdgeS002G006082P05U / q11EdgeS002G006082Y = q11EdgeS002G006082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G006082P05U = N3.frac (954296368406028789797) (627759102218075702500) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95095372987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (954296368406028789797 : Int) * 251103640887230281 * (95095372987500000000 : Int) = (954296368406028789797 : Int) * 627759102218075702500 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082P05U / q11EdgeS002G006082Y) = N3.frac (954296368406028789797) (95095372987500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082P05AtanArgument = N3.frac (954296368406028789797) (95095372987500000000) := rfl
  have hInt10 : (95095372987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (95095372987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (954296368406028789797 : Int) * 95095372987500000000 = (954296368406028789797 : Int) * 95095372987500000000 := rfl
  have hBridge13 : (q11EdgeS002G006082P05U / q11EdgeS002G006082Y) = q11EdgeS002G006082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082P05LogK : Int := 1
def q11EdgeS002G006082P05LogDown : Rat := ((160380532673 : Rat) / 137438953472)
def q11EdgeS002G006082P05LogUp : Rat := ((1283044261385 : Rat) / 1099511627776)
def q11EdgeS002G006082P05LogY : Rat := ((22941579201 : Rat) / 297819486145)
theorem q11EdgeS002G006082P05LogK_exact : logRed q11EdgeS002G006082P05LogArgument = q11EdgeS002G006082P05LogK := by
  have hBridge1 : q11EdgeS002G006082P05LogArgument = N3.frac (919724688716566767653440742736016411301209) (394081490417644418386395322020868506250000) := rfl
  have hInt2 : (394081490417644418386395322020868506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22346334550299170147740947690033243986311 : Int) * 919724688716566767653440742736016411301209 + (52152856929283371540695293475658050683871 : Int) * 394081490417644418386395322020868506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082P05LogArgument.num = (919724688716566767653440742736016411301209 : Int) ∧ q11EdgeS002G006082P05LogArgument.den = (394081490417644418386395322020868506250000 : Nat) := N3.canonical hInt2 (-22346334550299170147740947690033243986311) (52152856929283371540695293475658050683871) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 919724688716566767653440742736016411301209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (919724688716566767653440742736016411301209 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 919724688716566767653440742736016411301209 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 394081490417644418386395322020868506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (394081490417644418386395322020868506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 394081490417644418386395322020868506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (788162980835288836772790644041737012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (919724688716566767653440742736016411301209 : Int) * 1 * (788162980835288836772790644041737012500000 : Int) = (919724688716566767653440742736016411301209 : Int) * 394081490417644418386395322020868506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082P05LogArgument / pow2z (1 : Int)) = N3.frac (919724688716566767653440742736016411301209) (788162980835288836772790644041737012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (788162980835288836772790644041737012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788162980835288836772790644041737012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (919724688716566767653440742736016411301209 : Int) * 3 ≤ (4 : Int) * 788162980835288836772790644041737012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393477857191455044130840347958898816096373 rfl
  have hBridge42 : (q11EdgeS002G006082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (788162980835288836772790644041737012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788162980835288836772790644041737012499999 rfl
  have hInt45 : (2 : Int) * 788162980835288836772790644041737012500000 ≤ (919724688716566767653440742736016411301209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1182848104479122629414740940124575208903627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G006082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G006082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 919724688716566767653440742736016411301209 : Int) - (Nat.log2 394081490417644418386395322020868506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G006082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G006082P05LogDown_exact : rdn (q11EdgeS002G006082P05LogArgument / pow2z q11EdgeS002G006082P05LogK) = q11EdgeS002G006082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G006082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P05LogArgument = N3.frac (919724688716566767653440742736016411301209) (394081490417644418386395322020868506250000) := rfl
  have hInt10 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (788162980835288836772790644041737012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (919724688716566767653440742736016411301209 : Int) * 1 * (788162980835288836772790644041737012500000 : Int) = (919724688716566767653440742736016411301209 : Int) * 394081490417644418386395322020868506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P05LogArgument / pow2z q11EdgeS002G006082P05LogK) = N3.frac (919724688716566767653440742736016411301209) (788162980835288836772790644041737012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (788162980835288836772790644041737012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1283044261384 : Int) * 788162980835288836772790644041737012500000 ≤ (919724688716566767653440742736016411301209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 502314061375704779839726580204954526781184 rfl
  have hInt18 : (919724688716566767653440742736016411301209 : Int) * 1099511627776 < ((1283044261384 : Int)+1) * 788162980835288836772790644041737012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285848919459584056933064063836782485718815 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082P05LogArgument / pow2z q11EdgeS002G006082P05LogK)) = N3.frac (1283044261384) 1099511627776 := root129_rdn_cert (1283044261384 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P05LogDown = N3.frac (160380532673) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283044261384 : Int) * 137438953472 = (160380532673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082P05LogArgument / pow2z q11EdgeS002G006082P05LogK)) = q11EdgeS002G006082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P05LogUp_exact : rup (q11EdgeS002G006082P05LogArgument / pow2z q11EdgeS002G006082P05LogK) = q11EdgeS002G006082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G006082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P05LogArgument = N3.frac (919724688716566767653440742736016411301209) (394081490417644418386395322020868506250000) := rfl
  have hInt10 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (788162980835288836772790644041737012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (919724688716566767653440742736016411301209 : Int) * 1 * (788162980835288836772790644041737012500000 : Int) = (919724688716566767653440742736016411301209 : Int) * 394081490417644418386395322020868506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P05LogArgument / pow2z q11EdgeS002G006082P05LogK) = N3.frac (919724688716566767653440742736016411301209) (788162980835288836772790644041737012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (788162980835288836772790644041737012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1283044261385 : Int)-1) * 788162980835288836772790644041737012500000 < (919724688716566767653440742736016411301209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502314061375704779839726580204954526781183 rfl
  have hInt18 : (919724688716566767653440742736016411301209 : Int) * 1099511627776 ≤ (1283044261385 : Int) * 788162980835288836772790644041737012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285848919459584056933064063836782485718816 rfl
  have hBridge19 : (rup (q11EdgeS002G006082P05LogArgument / pow2z q11EdgeS002G006082P05LogK)) = N3.frac (1283044261385) 1099511627776 := root129_rup_cert (1283044261385 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P05LogUp = N3.frac (1283044261385) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283044261385 : Int) * 1099511627776 = (1283044261385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082P05LogArgument / pow2z q11EdgeS002G006082P05LogK)) = q11EdgeS002G006082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P05LogY_exact : logCoordinate q11EdgeS002G006082P05LogDown = q11EdgeS002G006082P05LogY := by
  have hBridge1 : q11EdgeS002G006082P05LogDown = N3.frac (160380532673) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((160380532673 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (22941579201 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082P05LogDown - (1 : Rat)) = N3.frac (22941579201) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((160380532673 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (297819486145 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082P05LogDown + (1 : Rat)) = N3.frac (297819486145) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22941579201 : Int) * 137438953472 * (297819486145 : Int) = (22941579201 : Int) * 137438953472 * (297819486145 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082P05LogDown - (1 : Rat)) / (q11EdgeS002G006082P05LogDown + (1 : Rat))) = N3.frac (22941579201) (297819486145) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082P05LogDown = ((q11EdgeS002G006082P05LogDown - (1 : Rat)) / (q11EdgeS002G006082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082P05LogDown = N3.frac (22941579201) (297819486145) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt23 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22941579201 : Int) * 297819486145 = (22941579201 : Int) * 297819486145 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082P05LogDown = q11EdgeS002G006082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082P05LogH0 : Rat := ((423528911527362735231729607804889129796958623136102816959176834540510694405145276153489666717500876835820081028018332 : Rat) / 422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125)
def q11EdgeS002G006082P05LogH1 : Rat := ((4782617583315026860999785417961312247668331664168362236744271950890692862519921737159663274221 : Rat) / 14296734747100425866343202291326427917472150179614065283189957505331909362377279387665777734375)
def q11EdgeS002G006082P05LogH2 : Rat := ((10791572908629540623076558142083215996832198490209767853909428629803232 : Rat) / 53729077616345182429530208169818726119526047456863497590854975770578125)
def q11EdgeS002G006082P05LogH3 : Rat := ((86938988120111172542463049145211955496031178807 : Rat) / 605763588519133095341018600036502916645916898125)
def q11EdgeS002G006082P05LogH4 : Rat := ((980397754110512118756884 : Rat) / 8780948186439512849141475)
def q11EdgeS002G006082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P05LogP1 : Rat := ((526316056235755798401 : Rat) / 88696446327671846961025)
def q11EdgeS002G006082P05LogP2 : Rat := ((277008591051559260042671649391692954156801 : Rat) / 7867059591157572666766475325149388527869050625)
def q11EdgeS002G006082P05LogP3 : Rat := ((145794069185679943943233791718175466826222426281138911499075201 : Rat) / 697780228783703667915976729478165274279559057881344124556558126890625)
def q11EdgeS002G006082P05LogP4 : Rat := ((76733759516369996957504504243425582004257223543666736719047576805779809784894553601 : Rat) / 61890626610824354399754122473274579729316667444216732827662153702735538365269607738812890625)
def q11EdgeS002G006082P05LogP5 : Rat := ((40386209688798752974497910537673431516447727645654780165868186703040432184566898194402645209800244592001 : Rat) / 5489478641372961296646633163821315648085703165524003179926312722445626164711174406369935070380149246882501962890625)
def q11EdgeS002G006082P05LogP6 : Rat := ((21255910609718830152828960608545048382638338180788719628930312557842277041418142909688187177006838212200090281568278253190401 : Rat) / 486897247681437832779884493380892505613370123011237402909019044289541658780220430436291461498226274441324780190004417483001038730712890625)
theorem q11EdgeS002G006082P05LogH6_exact : hsum (q11EdgeS002G006082P05LogY ^ 2) 6 0 = q11EdgeS002G006082P05LogH6 := by
  have hBridge1 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt2 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge6 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge8 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082P05LogH5_exact : hsum (q11EdgeS002G006082P05LogY ^ 2) 5 1 = q11EdgeS002G006082P05LogH5 := by
  have hBridge1 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt2 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge6 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge8 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (526316056235755798401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 88696446327671846961025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH6)) = q11EdgeS002G006082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P05LogY ^ 2) 5 0 q11EdgeS002G006082P05LogH6 q11EdgeS002G006082P05LogH5 q11EdgeS002G006082P05LogH6_exact hBridge32
theorem q11EdgeS002G006082P05LogH4_exact : hsum (q11EdgeS002G006082P05LogY ^ 2) 4 2 = q11EdgeS002G006082P05LogH4 := by
  have hBridge1 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt2 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge6 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge8 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P05LogH4 = N3.frac (980397754110512118756884) (8780948186439512849141475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (975660909604390316571275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (526316056235755798401 : Int) * (1 : Int) * (975660909604390316571275 : Int) = (526316056235755798401 : Int) * 88696446327671846961025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH5) = N3.frac (526316056235755798401) (975660909604390316571275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (975660909604390316571275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8780948186439512849141475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 975660909604390316571275 + (526316056235755798401 : Int) * 9) * (8780948186439512849141475 : Int) = (980397754110512118756884 : Int) * 9 * 975660909604390316571275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH5)) = N3.frac (980397754110512118756884) (8780948186439512849141475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8780948186439512849141475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8780948186439512849141475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (980397754110512118756884 : Int) * 8780948186439512849141475 = (980397754110512118756884 : Int) * 8780948186439512849141475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH5)) = q11EdgeS002G006082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P05LogY ^ 2) 4 1 q11EdgeS002G006082P05LogH5 q11EdgeS002G006082P05LogH4 q11EdgeS002G006082P05LogH5_exact hBridge32
theorem q11EdgeS002G006082P05LogH3_exact : hsum (q11EdgeS002G006082P05LogY ^ 2) 3 3 = q11EdgeS002G006082P05LogH3 := by
  have hBridge1 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt2 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge6 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge8 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P05LogH3 = N3.frac (86938988120111172542463049145211955496031178807) (605763588519133095341018600036502916645916898125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P05LogH4 = N3.frac (980397754110512118756884) (8780948186439512849141475) := rfl
  have hInt19 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8780948186439512849141475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86537655502733299334431228576643273806559556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (526316056235755798401 : Int) * (980397754110512118756884 : Int) * (86537655502733299334431228576643273806559556875 : Int) = (57333231053981886861688652652668812781660276 : Int) * 88696446327671846961025 * 8780948186439512849141475 := rfl
  have hBridge23 : ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH4) = N3.frac (57333231053981886861688652652668812781660276) (86537655502733299334431228576643273806559556875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86537655502733299334431228576643273806559556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (605763588519133095341018600036502916645916898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86537655502733299334431228576643273806559556875 + (57333231053981886861688652652668812781660276 : Int) * 7) * (605763588519133095341018600036502916645916898125 : Int) = (86938988120111172542463049145211955496031178807 : Int) * 7 * 86537655502733299334431228576643273806559556875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH4)) = N3.frac (86938988120111172542463049145211955496031178807) (605763588519133095341018600036502916645916898125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (605763588519133095341018600036502916645916898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (605763588519133095341018600036502916645916898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86938988120111172542463049145211955496031178807 : Int) * 605763588519133095341018600036502916645916898125 = (86938988120111172542463049145211955496031178807 : Int) * 605763588519133095341018600036502916645916898125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH4)) = q11EdgeS002G006082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P05LogY ^ 2) 3 2 q11EdgeS002G006082P05LogH4 q11EdgeS002G006082P05LogH3 q11EdgeS002G006082P05LogH4_exact hBridge32
theorem q11EdgeS002G006082P05LogH2_exact : hsum (q11EdgeS002G006082P05LogY ^ 2) 2 4 = q11EdgeS002G006082P05LogH2 := by
  have hBridge1 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt2 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge6 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge8 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P05LogH2 = N3.frac (10791572908629540623076558142083215996832198490209767853909428629803232) (53729077616345182429530208169818726119526047456863497590854975770578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P05LogH3 = N3.frac (86938988120111172542463049145211955496031178807) (605763588519133095341018600036502916645916898125) := rfl
  have hInt19 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (605763588519133095341018600036502916645916898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53729077616345182429530208169818726119526047456863497590854975770578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (526316056235755798401 : Int) * (86938988120111172542463049145211955496031178807 : Int) * (53729077616345182429530208169818726119526047456863497590854975770578125 : Int) = (45757385360504137170516508119470772926988998837068335738433475687607 : Int) * 88696446327671846961025 * 605763588519133095341018600036502916645916898125 := rfl
  have hBridge23 : ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH3) = N3.frac (45757385360504137170516508119470772926988998837068335738433475687607) (53729077616345182429530208169818726119526047456863497590854975770578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53729077616345182429530208169818726119526047456863497590854975770578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53729077616345182429530208169818726119526047456863497590854975770578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53729077616345182429530208169818726119526047456863497590854975770578125 + (45757385360504137170516508119470772926988998837068335738433475687607 : Int) * 5) * (53729077616345182429530208169818726119526047456863497590854975770578125 : Int) = (10791572908629540623076558142083215996832198490209767853909428629803232 : Int) * 5 * 53729077616345182429530208169818726119526047456863497590854975770578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH3)) = N3.frac (10791572908629540623076558142083215996832198490209767853909428629803232) (53729077616345182429530208169818726119526047456863497590854975770578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53729077616345182429530208169818726119526047456863497590854975770578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53729077616345182429530208169818726119526047456863497590854975770578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10791572908629540623076558142083215996832198490209767853909428629803232 : Int) * 53729077616345182429530208169818726119526047456863497590854975770578125 = (10791572908629540623076558142083215996832198490209767853909428629803232 : Int) * 53729077616345182429530208169818726119526047456863497590854975770578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH3)) = q11EdgeS002G006082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P05LogY ^ 2) 2 3 q11EdgeS002G006082P05LogH3 q11EdgeS002G006082P05LogH2 q11EdgeS002G006082P05LogH3_exact hBridge32
theorem q11EdgeS002G006082P05LogH1_exact : hsum (q11EdgeS002G006082P05LogY ^ 2) 1 5 = q11EdgeS002G006082P05LogH1 := by
  have hBridge1 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt2 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge6 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge8 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P05LogH1 = N3.frac (4782617583315026860999785417961312247668331664168362236744271950890692862519921737159663274221) (14296734747100425866343202291326427917472150179614065283189957505331909362377279387665777734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P05LogH2 = N3.frac (10791572908629540623076558142083215996832198490209767853909428629803232) (53729077616345182429530208169818726119526047456863497590854975770578125) := rfl
  have hInt19 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53729077616345182429530208169818726119526047456863497590854975770578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4765578249033475288781067430442142639157383393204688427729985835110636454125759795888592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (526316056235755798401 : Int) * (10791572908629540623076558142083215996832198490209767853909428629803232 : Int) * (4765578249033475288781067430442142639157383393204688427729985835110636454125759795888592578125 : Int) = (5679778093850524072905995839723202836982756987891269671428705260018802798053980423690232032 : Int) * 88696446327671846961025 * 53729077616345182429530208169818726119526047456863497590854975770578125 := rfl
  have hBridge23 : ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH2) = N3.frac (5679778093850524072905995839723202836982756987891269671428705260018802798053980423690232032) (4765578249033475288781067430442142639157383393204688427729985835110636454125759795888592578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4765578249033475288781067430442142639157383393204688427729985835110636454125759795888592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14296734747100425866343202291326427917472150179614065283189957505331909362377279387665777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4765578249033475288781067430442142639157383393204688427729985835110636454125759795888592578125 + (5679778093850524072905995839723202836982756987891269671428705260018802798053980423690232032 : Int) * 3) * (14296734747100425866343202291326427917472150179614065283189957505331909362377279387665777734375 : Int) = (4782617583315026860999785417961312247668331664168362236744271950890692862519921737159663274221 : Int) * 3 * 4765578249033475288781067430442142639157383393204688427729985835110636454125759795888592578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH2)) = N3.frac (4782617583315026860999785417961312247668331664168362236744271950890692862519921737159663274221) (14296734747100425866343202291326427917472150179614065283189957505331909362377279387665777734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14296734747100425866343202291326427917472150179614065283189957505331909362377279387665777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14296734747100425866343202291326427917472150179614065283189957505331909362377279387665777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4782617583315026860999785417961312247668331664168362236744271950890692862519921737159663274221 : Int) * 14296734747100425866343202291326427917472150179614065283189957505331909362377279387665777734375 = (4782617583315026860999785417961312247668331664168362236744271950890692862519921737159663274221 : Int) * 14296734747100425866343202291326427917472150179614065283189957505331909362377279387665777734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH2)) = q11EdgeS002G006082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P05LogY ^ 2) 1 4 q11EdgeS002G006082P05LogH2 q11EdgeS002G006082P05LogH1 q11EdgeS002G006082P05LogH2_exact hBridge32
theorem q11EdgeS002G006082P05LogH0_exact : hsum (q11EdgeS002G006082P05LogY ^ 2) 0 6 = q11EdgeS002G006082P05LogH0 := by
  have hBridge1 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt2 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge6 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge8 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P05LogH0 = N3.frac (423528911527362735231729607804889129796958623136102816959176834540510694405145276153489666717500876835820081028018332) (422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P05LogH1 = N3.frac (4782617583315026860999785417961312247668331664168362236744271950890692862519921737159663274221) (14296734747100425866343202291326427917472150179614065283189957505331909362377279387665777734375) := rfl
  have hInt19 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14296734747100425866343202291326427917472150179614065283189957505331909362377279387665777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (526316056235755798401 : Int) * (4782617583315026860999785417961312247668331664168362236744271950890692862519921737159663274221 : Int) * (422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125 : Int) = (839056141644715389938854190647824894359479390754572104850754912197479722384846863004666298229384825867429885440207 : Int) * 88696446327671846961025 * 14296734747100425866343202291326427917472150179614065283189957505331909362377279387665777734375 := rfl
  have hBridge23 : ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH1) = N3.frac (839056141644715389938854190647824894359479390754572104850754912197479722384846863004666298229384825867429885440207) (422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125 + (839056141644715389938854190647824894359479390754572104850754912197479722384846863004666298229384825867429885440207 : Int) * 1) * (422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125 : Int) = (423528911527362735231729607804889129796958623136102816959176834540510694405145276153489666717500876835820081028018332 : Int) * 1 * 422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH1)) = N3.frac (423528911527362735231729607804889129796958623136102816959176834540510694405145276153489666717500876835820081028018332) (422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (423528911527362735231729607804889129796958623136102816959176834540510694405145276153489666717500876835820081028018332 : Int) * 422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125 = (423528911527362735231729607804889129796958623136102816959176834540510694405145276153489666717500876835820081028018332 : Int) * 422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P05LogY ^ 2) * q11EdgeS002G006082P05LogH1)) = q11EdgeS002G006082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P05LogY ^ 2) 0 5 q11EdgeS002G006082P05LogH1 q11EdgeS002G006082P05LogH0 q11EdgeS002G006082P05LogH1_exact hBridge32
theorem q11EdgeS002G006082P05LogP0_exact : (q11EdgeS002G006082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P05LogP0 := by
  have hBridge1 : q11EdgeS002G006082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082P05LogP1_exact : (q11EdgeS002G006082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P05LogP1 := by
  have hBridge1 : q11EdgeS002G006082P05LogP1 = N3.frac (526316056235755798401) (88696446327671846961025) := rfl
  have hBridge2 : q11EdgeS002G006082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt4 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge8 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge10 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (526316056235755798401 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 1 * 88696446327671846961025 := rfl
  have hBridge15 : (q11EdgeS002G006082P05LogP0 * (q11EdgeS002G006082P05LogY ^ 2)) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (526316056235755798401 : Int) * 88696446327671846961025 = (526316056235755798401 : Int) * 88696446327671846961025 := rfl
  have hBridge19 : (q11EdgeS002G006082P05LogP0 * (q11EdgeS002G006082P05LogY ^ 2)) = q11EdgeS002G006082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P05LogY ^ 2) 0 q11EdgeS002G006082P05LogP0 q11EdgeS002G006082P05LogP1 q11EdgeS002G006082P05LogP0_exact hBridge19
theorem q11EdgeS002G006082P05LogP2_exact : (q11EdgeS002G006082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P05LogP2 := by
  have hBridge1 : q11EdgeS002G006082P05LogP2 = N3.frac (277008591051559260042671649391692954156801) (7867059591157572666766475325149388527869050625) := rfl
  have hBridge2 : q11EdgeS002G006082P05LogP1 = N3.frac (526316056235755798401) (88696446327671846961025) := rfl
  have hBridge3 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt4 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge8 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge10 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge9.trans hBridge8
  have hInt11 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7867059591157572666766475325149388527869050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (526316056235755798401 : Int) * (526316056235755798401 : Int) * (7867059591157572666766475325149388527869050625 : Int) = (277008591051559260042671649391692954156801 : Int) * 88696446327671846961025 * 88696446327671846961025 := rfl
  have hBridge15 : (q11EdgeS002G006082P05LogP1 * (q11EdgeS002G006082P05LogY ^ 2)) = N3.frac (277008591051559260042671649391692954156801) (7867059591157572666766475325149388527869050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7867059591157572666766475325149388527869050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7867059591157572666766475325149388527869050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (277008591051559260042671649391692954156801 : Int) * 7867059591157572666766475325149388527869050625 = (277008591051559260042671649391692954156801 : Int) * 7867059591157572666766475325149388527869050625 := rfl
  have hBridge19 : (q11EdgeS002G006082P05LogP1 * (q11EdgeS002G006082P05LogY ^ 2)) = q11EdgeS002G006082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P05LogY ^ 2) 1 q11EdgeS002G006082P05LogP1 q11EdgeS002G006082P05LogP2 q11EdgeS002G006082P05LogP1_exact hBridge19
theorem q11EdgeS002G006082P05LogP3_exact : (q11EdgeS002G006082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P05LogP3 := by
  have hBridge1 : q11EdgeS002G006082P05LogP3 = N3.frac (145794069185679943943233791718175466826222426281138911499075201) (697780228783703667915976729478165274279559057881344124556558126890625) := rfl
  have hBridge2 : q11EdgeS002G006082P05LogP2 = N3.frac (277008591051559260042671649391692954156801) (7867059591157572666766475325149388527869050625) := rfl
  have hBridge3 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt4 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge8 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge10 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge9.trans hBridge8
  have hInt11 : (7867059591157572666766475325149388527869050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (697780228783703667915976729478165274279559057881344124556558126890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (277008591051559260042671649391692954156801 : Int) * (526316056235755798401 : Int) * (697780228783703667915976729478165274279559057881344124556558126890625 : Int) = (145794069185679943943233791718175466826222426281138911499075201 : Int) * 7867059591157572666766475325149388527869050625 * 88696446327671846961025 := rfl
  have hBridge15 : (q11EdgeS002G006082P05LogP2 * (q11EdgeS002G006082P05LogY ^ 2)) = N3.frac (145794069185679943943233791718175466826222426281138911499075201) (697780228783703667915976729478165274279559057881344124556558126890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (697780228783703667915976729478165274279559057881344124556558126890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (697780228783703667915976729478165274279559057881344124556558126890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145794069185679943943233791718175466826222426281138911499075201 : Int) * 697780228783703667915976729478165274279559057881344124556558126890625 = (145794069185679943943233791718175466826222426281138911499075201 : Int) * 697780228783703667915976729478165274279559057881344124556558126890625 := rfl
  have hBridge19 : (q11EdgeS002G006082P05LogP2 * (q11EdgeS002G006082P05LogY ^ 2)) = q11EdgeS002G006082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P05LogY ^ 2) 2 q11EdgeS002G006082P05LogP2 q11EdgeS002G006082P05LogP3 q11EdgeS002G006082P05LogP2_exact hBridge19
theorem q11EdgeS002G006082P05LogP4_exact : (q11EdgeS002G006082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P05LogP4 := by
  have hBridge1 : q11EdgeS002G006082P05LogP4 = N3.frac (76733759516369996957504504243425582004257223543666736719047576805779809784894553601) (61890626610824354399754122473274579729316667444216732827662153702735538365269607738812890625) := rfl
  have hBridge2 : q11EdgeS002G006082P05LogP3 = N3.frac (145794069185679943943233791718175466826222426281138911499075201) (697780228783703667915976729478165274279559057881344124556558126890625) := rfl
  have hBridge3 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt4 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge8 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge10 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge9.trans hBridge8
  have hInt11 : (697780228783703667915976729478165274279559057881344124556558126890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61890626610824354399754122473274579729316667444216732827662153702735538365269607738812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145794069185679943943233791718175466826222426281138911499075201 : Int) * (526316056235755798401 : Int) * (61890626610824354399754122473274579729316667444216732827662153702735538365269607738812890625 : Int) = (76733759516369996957504504243425582004257223543666736719047576805779809784894553601 : Int) * 697780228783703667915976729478165274279559057881344124556558126890625 * 88696446327671846961025 := rfl
  have hBridge15 : (q11EdgeS002G006082P05LogP3 * (q11EdgeS002G006082P05LogY ^ 2)) = N3.frac (76733759516369996957504504243425582004257223543666736719047576805779809784894553601) (61890626610824354399754122473274579729316667444216732827662153702735538365269607738812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61890626610824354399754122473274579729316667444216732827662153702735538365269607738812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61890626610824354399754122473274579729316667444216732827662153702735538365269607738812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76733759516369996957504504243425582004257223543666736719047576805779809784894553601 : Int) * 61890626610824354399754122473274579729316667444216732827662153702735538365269607738812890625 = (76733759516369996957504504243425582004257223543666736719047576805779809784894553601 : Int) * 61890626610824354399754122473274579729316667444216732827662153702735538365269607738812890625 := rfl
  have hBridge19 : (q11EdgeS002G006082P05LogP3 * (q11EdgeS002G006082P05LogY ^ 2)) = q11EdgeS002G006082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P05LogY ^ 2) 3 q11EdgeS002G006082P05LogP3 q11EdgeS002G006082P05LogP4 q11EdgeS002G006082P05LogP3_exact hBridge19
theorem q11EdgeS002G006082P05LogP5_exact : (q11EdgeS002G006082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P05LogP5 := by
  have hBridge1 : q11EdgeS002G006082P05LogP5 = N3.frac (40386209688798752974497910537673431516447727645654780165868186703040432184566898194402645209800244592001) (5489478641372961296646633163821315648085703165524003179926312722445626164711174406369935070380149246882501962890625) := rfl
  have hBridge2 : q11EdgeS002G006082P05LogP4 = N3.frac (76733759516369996957504504243425582004257223543666736719047576805779809784894553601) (61890626610824354399754122473274579729316667444216732827662153702735538365269607738812890625) := rfl
  have hBridge3 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt4 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge8 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge10 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge9.trans hBridge8
  have hInt11 : (61890626610824354399754122473274579729316667444216732827662153702735538365269607738812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5489478641372961296646633163821315648085703165524003179926312722445626164711174406369935070380149246882501962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76733759516369996957504504243425582004257223543666736719047576805779809784894553601 : Int) * (526316056235755798401 : Int) * (5489478641372961296646633163821315648085703165524003179926312722445626164711174406369935070380149246882501962890625 : Int) = (40386209688798752974497910537673431516447727645654780165868186703040432184566898194402645209800244592001 : Int) * 61890626610824354399754122473274579729316667444216732827662153702735538365269607738812890625 * 88696446327671846961025 := rfl
  have hBridge15 : (q11EdgeS002G006082P05LogP4 * (q11EdgeS002G006082P05LogY ^ 2)) = N3.frac (40386209688798752974497910537673431516447727645654780165868186703040432184566898194402645209800244592001) (5489478641372961296646633163821315648085703165524003179926312722445626164711174406369935070380149246882501962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5489478641372961296646633163821315648085703165524003179926312722445626164711174406369935070380149246882501962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5489478641372961296646633163821315648085703165524003179926312722445626164711174406369935070380149246882501962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40386209688798752974497910537673431516447727645654780165868186703040432184566898194402645209800244592001 : Int) * 5489478641372961296646633163821315648085703165524003179926312722445626164711174406369935070380149246882501962890625 = (40386209688798752974497910537673431516447727645654780165868186703040432184566898194402645209800244592001 : Int) * 5489478641372961296646633163821315648085703165524003179926312722445626164711174406369935070380149246882501962890625 := rfl
  have hBridge19 : (q11EdgeS002G006082P05LogP4 * (q11EdgeS002G006082P05LogY ^ 2)) = q11EdgeS002G006082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P05LogY ^ 2) 4 q11EdgeS002G006082P05LogP4 q11EdgeS002G006082P05LogP5 q11EdgeS002G006082P05LogP4_exact hBridge19
theorem q11EdgeS002G006082P05LogP6_exact : (q11EdgeS002G006082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P05LogP6 := by
  have hBridge1 : q11EdgeS002G006082P05LogP6 = N3.frac (21255910609718830152828960608545048382638338180788719628930312557842277041418142909688187177006838212200090281568278253190401) (486897247681437832779884493380892505613370123011237402909019044289541658780220430436291461498226274441324780190004417483001038730712890625) := rfl
  have hBridge2 : q11EdgeS002G006082P05LogP5 = N3.frac (40386209688798752974497910537673431516447727645654780165868186703040432184566898194402645209800244592001) (5489478641372961296646633163821315648085703165524003179926312722445626164711174406369935070380149246882501962890625) := rfl
  have hBridge3 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hInt4 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge8 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge10 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge9.trans hBridge8
  have hInt11 : (5489478641372961296646633163821315648085703165524003179926312722445626164711174406369935070380149246882501962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (486897247681437832779884493380892505613370123011237402909019044289541658780220430436291461498226274441324780190004417483001038730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40386209688798752974497910537673431516447727645654780165868186703040432184566898194402645209800244592001 : Int) * (526316056235755798401 : Int) * (486897247681437832779884493380892505613370123011237402909019044289541658780220430436291461498226274441324780190004417483001038730712890625 : Int) = (21255910609718830152828960608545048382638338180788719628930312557842277041418142909688187177006838212200090281568278253190401 : Int) * 5489478641372961296646633163821315648085703165524003179926312722445626164711174406369935070380149246882501962890625 * 88696446327671846961025 := rfl
  have hBridge15 : (q11EdgeS002G006082P05LogP5 * (q11EdgeS002G006082P05LogY ^ 2)) = N3.frac (21255910609718830152828960608545048382638338180788719628930312557842277041418142909688187177006838212200090281568278253190401) (486897247681437832779884493380892505613370123011237402909019044289541658780220430436291461498226274441324780190004417483001038730712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (486897247681437832779884493380892505613370123011237402909019044289541658780220430436291461498226274441324780190004417483001038730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (486897247681437832779884493380892505613370123011237402909019044289541658780220430436291461498226274441324780190004417483001038730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21255910609718830152828960608545048382638338180788719628930312557842277041418142909688187177006838212200090281568278253190401 : Int) * 486897247681437832779884493380892505613370123011237402909019044289541658780220430436291461498226274441324780190004417483001038730712890625 = (21255910609718830152828960608545048382638338180788719628930312557842277041418142909688187177006838212200090281568278253190401 : Int) * 486897247681437832779884493380892505613370123011237402909019044289541658780220430436291461498226274441324780190004417483001038730712890625 := rfl
  have hBridge19 : (q11EdgeS002G006082P05LogP5 * (q11EdgeS002G006082P05LogY ^ 2)) = q11EdgeS002G006082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P05LogY ^ 2) 5 q11EdgeS002G006082P05LogP5 q11EdgeS002G006082P05LogP6 q11EdgeS002G006082P05LogP5_exact hBridge19
def q11EdgeS002G006082P05LogPositive : QI := ⟨((58240901227 : Rat) / 68719476736), ((465927209817 : Rat) / 549755813888)⟩
theorem q11EdgeS002G006082P05LogPositive_exact : logPos q11EdgeS002G006082P05LogArgument q11EdgeS002G006082P05LogK = q11EdgeS002G006082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082P05LogArgument q11EdgeS002G006082P05LogK q11EdgeS002G006082P05LogDown q11EdgeS002G006082P05LogUp q11EdgeS002G006082P05LogY q11EdgeS002G006082P05LogH0 q11EdgeS002G006082P05LogP6 q11EdgeS002G006082P05LogPositive
    q11EdgeS002G006082P05LogDown_exact q11EdgeS002G006082P05LogUp_exact q11EdgeS002G006082P05LogY_exact q11EdgeS002G006082P05LogH0_exact q11EdgeS002G006082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P05LogDown = N3.frac (160380532673) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G006082P05LogUp = N3.frac (1283044261385) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G006082P05LogY = N3.frac (22941579201) (297819486145) := rfl
  have hBridge7 : q11EdgeS002G006082P05LogH0 = N3.frac (423528911527362735231729607804889129796958623136102816959176834540510694405145276153489666717500876835820081028018332) (422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125) := rfl
  have hBridge8 : q11EdgeS002G006082P05LogP6 = N3.frac (21255910609718830152828960608545048382638338180788719628930312557842277041418142909688187177006838212200090281568278253190401) (486897247681437832779884493380892505613370123011237402909019044289541658780220430436291461498226274441324780190004417483001038730712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (160380532673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160380532672 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (297819486145 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297819486144 rfl
  have hInt15 : (0 : Int) * 297819486145 ≤ (22941579201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22941579201 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G006082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22941579201 : Int) * (423528911527362735231729607804889129796958623136102816959176834540510694405145276153489666717500876835820081028018332 : Int) * (125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125 : Int) = (9716422067718314068974717885672531726260895301596813777748161333375598538683147934786299821534640058715912662690520063657912732 : Int) * 297819486145 * 422689855385718019841790753614241304902599143745348244854326079628313214682760429290485000419271492009952651142578125 := rfl
  have hBridge21 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogH0) = N3.frac (9716422067718314068974717885672531726260895301596813777748161333375598538683147934786299821534640058715912662690520063657912732) (125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (9716422067718314068974717885672531726260895301596813777748161333375598538683147934786299821534640058715912662690520063657912732 : Int) * (125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125 : Int) = (19432844135436628137949435771345063452521790603193627555496322666751197077366295869572599643069280117431825325381040127315825464 : Int) * 1 * 125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogH0)) = N3.frac (19432844135436628137949435771345063452521790603193627555496322666751197077366295869572599643069280117431825325381040127315825464) (125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (486897247681437832779884493380892505613370123011237402909019044289541658780220430436291461498226274441324780190004417483001038730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (145007488109900608013267636711151059783255418076902163394968379956330293415496176082367041222852800883053092989242191080067423627282156115465087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22941579201 : Int) * (21255910609718830152828960608545048382638338180788719628930312557842277041418142909688187177006838212200090281568278253190401 : Int) * (145007488109900608013267636711151059783255418076902163394968379956330293415496176082367041222852800883053092989242191080067423627282156115465087890625 : Int) = (487644156742240742292192534007445384846674388713586668014488096455423492411878282920948136335414984963781615653949046034773515474449601 : Int) * 297819486145 * 486897247681437832779884493380892505613370123011237402909019044289541658780220430436291461498226274441324780190004417483001038730712890625 := rfl
  have hBridge31 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogP6) = N3.frac (487644156742240742292192534007445384846674388713586668014488096455423492411878282920948136335414984963781615653949046034773515474449601) (145007488109900608013267636711151059783255418076902163394968379956330293415496176082367041222852800883053092989242191080067423627282156115465087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (297819486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22941579201 : Int) * (22941579201 : Int) * (88696446327671846961025 : Int) = (526316056235755798401 : Int) * 297819486145 * 297819486145 := rfl
  have hBridge36 : (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) = N3.frac (526316056235755798401) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G006082P05LogY ^ 2) = (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogY) := pow_two q11EdgeS002G006082P05LogY
  have hBridge38 : (q11EdgeS002G006082P05LogY ^ 2) = N3.frac (526316056235755798401) (88696446327671846961025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 88696446327671846961025 - (526316056235755798401 : Int) * 1) * (88696446327671846961025 : Int) = (88170130271436091162624 : Int) * 1 * 88696446327671846961025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G006082P05LogY ^ 2)) = N3.frac (88170130271436091162624) (88696446327671846961025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (145007488109900608013267636711151059783255418076902163394968379956330293415496176082367041222852800883053092989242191080067423627282156115465087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88696446327671846961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (144147027827369022377003382236518928598520583383500685525899808011302534349999457050218460451395295022710406080732615861472820092925588275200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (88170130271436091162624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (487644156742240742292192534007445384846674388713586668014488096455423492411878282920948136335414984963781615653949046034773515474449601 : Int) * 88696446327671846961025 * (144147027827369022377003382236518928598520583383500685525899808011302534349999457050218460451395295022710406080732615861472820092925588275200000000000 : Int) = (487644156742240742292192534007445384846674388713586668014488096455423492411878282920948136335414984963781615653949046034773515474449601 : Int) * 145007488109900608013267636711151059783255418076902163394968379956330293415496176082367041222852800883053092989242191080067423627282156115465087890625 * (88170130271436091162624 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogP6) / ((1 : Rat) - (q11EdgeS002G006082P05LogY ^ 2))) = N3.frac (487644156742240742292192534007445384846674388713586668014488096455423492411878282920948136335414984963781615653949046034773515474449601) (144147027827369022377003382236518928598520583383500685525899808011302534349999457050218460451395295022710406080732615861472820092925588275200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (144147027827369022377003382236518928598520583383500685525899808011302534349999457050218460451395295022710406080732615861472820092925588275200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (72073513913684511188501691118259464299260291691750342762949904005651267174999728525109230225697647511355203040366307930736410046462794137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (487644156742240742292192534007445384846674388713586668014488096455423492411878282920948136335414984963781615653949046034773515474449601 : Int) * (72073513913684511188501691118259464299260291691750342762949904005651267174999728525109230225697647511355203040366307930736410046462794137600000000000 : Int) = (487644156742240742292192534007445384846674388713586668014488096455423492411878282920948136335414984963781615653949046034773515474449601 : Int) * 1 * 144147027827369022377003382236518928598520583383500685525899808011302534349999457050218460451395295022710406080732615861472820092925588275200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogP6) / ((1 : Rat) - (q11EdgeS002G006082P05LogY ^ 2)))) = N3.frac (487644156742240742292192534007445384846674388713586668014488096455423492411878282920948136335414984963781615653949046034773515474449601) (72073513913684511188501691118259464299260291691750342762949904005651267174999728525109230225697647511355203040366307930736410046462794137600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G006082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G006082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G006082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G006082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1283044261385 : Int) * 137438953472 - (160380532673 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G006082P05LogUp - q11EdgeS002G006082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1283044261384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (160380532673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1283044261384 : Int) = (1 : Int) * 1099511627776 * (160380532673 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G006082P05LogUp - q11EdgeS002G006082P05LogDown) / q11EdgeS002G006082P05LogDown) = N3.frac (1) (1283044261384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (72073513913684511188501691118259464299260291691750342762949904005651267174999728525109230225697647511355203040366307930736410046462794137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5549660571353707361514630216105978751043042460264776392747142608435147572474979096433410727378718858374350634108205710666703573577635148595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((19432844135436628137949435771345063452521790603193627555496322666751197077366295869572599643069280117431825325381040127315825464 : Int) * 72073513913684511188501691118259464299260291691750342762949904005651267174999728525109230225697647511355203040366307930736410046462794137600000000000 - (487644156742240742292192534007445384846674388713586668014488096455423492411878282920948136335414984963781615653949046034773515474449601 : Int) * 125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125) * (5549660571353707361514630216105978751043042460264776392747142608435147572474979096433410727378718858374350634108205710666703573577635148595200000000000 : Int) = (856698199482942632389980572489340668776110418652896350719072573265046684961413405414763162603825494131739366391334210162653976726308610464823479509491 : Int) * 125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125 * 72073513913684511188501691118259464299260291691750342762949904005651267174999728525109230225697647511355203040366307930736410046462794137600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogP6) / ((1 : Rat) - (q11EdgeS002G006082P05LogY ^ 2))))) = N3.frac (856698199482942632389980572489340668776110418652896350719072573265046684961413405414763162603825494131739366391334210162653976726308610464823479509491) (5549660571353707361514630216105978751043042460264776392747142608435147572474979096433410727378718858374350634108205710666703573577635148595200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G006082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5549660571353707361514630216105978751043042460264776392747142608435147572474979096433410727378718858374350634108205710666703573577635148595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (54195904017126048452291310704159948740654711526023206960421314535499488012450967738607526634557801351312017911212946393229527085719093248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((856698199482942632389980572489340668776110418652896350719072573265046684961413405414763162603825494131739366391334210162653976726308610464823479509491 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5549660571353707361514630216105978751043042460264776392747142608435147572474979096433410727378718858374350634108205710666703573577635148595200000000000) * (54195904017126048452291310704159948740654711526023206960421314535499488012450967738607526634557801351312017911212946393229527085719093248000000000000000000000 : Int) = (45931931421693946077686169049017292141907394601778435376761289749441692580362636409317270202257290172904918527813745906282664835600806978992342382780908563291 : Int) * 5549660571353707361514630216105978751043042460264776392747142608435147572474979096433410727378718858374350634108205710666703573577635148595200000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogP6) / ((1 : Rat) - (q11EdgeS002G006082P05LogY ^ 2))))) + ((q11EdgeS002G006082P05LogK : Rat) * L2.lo)) = N3.frac (45931931421693946077686169049017292141907394601778435376761289749441692580362636409317270202257290172904918527813745906282664835600806978992342382780908563291) (54195904017126048452291310704159948740654711526023206960421314535499488012450967738607526634557801351312017911212946393229527085719093248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (72073513913684511188501691118259464299260291691750342762949904005651267174999728525109230225697647511355203040366307930736410046462794137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1109932114270741472302926043221195750208608492052955278549428521687029514494995819286682145475743771674870126821641142133340714715527029719040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((19432844135436628137949435771345063452521790603193627555496322666751197077366295869572599643069280117431825325381040127315825464 : Int) * 72073513913684511188501691118259464299260291691750342762949904005651267174999728525109230225697647511355203040366307930736410046462794137600000000000 + (487644156742240742292192534007445384846674388713586668014488096455423492411878282920948136335414984963781615653949046034773515474449601 : Int) * 125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125) * (1109932114270741472302926043221195750208608492052955278549428521687029514494995819286682145475743771674870126821641142133340714715527029719040000000000 : Int) = (171339639896603545918023775512730733285269513048432547714986893122384183225653508126518918371879064028947004059803726506292936975879593117241308949609 : Int) * 125885275529678901441149036438005646980126346265156605016593033415176594189932780241431849762697545305651571789063064318017578125 * 72073513913684511188501691118259464299260291691750342762949904005651267174999728525109230225697647511355203040366307930736410046462794137600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogP6) / ((1 : Rat) - (q11EdgeS002G006082P05LogY ^ 2))))) = N3.frac (171339639896603545918023775512730733285269513048432547714986893122384183225653508126518918371879064028947004059803726506292936975879593117241308949609) (1109932114270741472302926043221195750208608492052955278549428521687029514494995819286682145475743771674870126821641142133340714715527029719040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1109932114270741472302926043221195750208608492052955278549428521687029514494995819286682145475743771674870126821641142133340714715527029719040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1283044261384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109932114270741472302926043221195750208608492052955278549428521687029514494995819286682145475743771674870126821641142133340714715527029719040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((171339639896603545918023775512730733285269513048432547714986893122384183225653508126518918371879064028947004059803726506292936975879593117241308949609 : Int) * 1283044261384 + (1 : Int) * 1109932114270741472302926043221195750208608492052955278549428521687029514494995819286682145475743771674870126821641142133340714715527029719040000000000) * (1109932114270741472302926043221195750208608492052955278549428521687029514494995819286682145475743771674870126821641142133340714715527029719040000000000 : Int) = (171339639897468622944340447447244241093530547584821289825637804102967633811028897985895598217599551675256718168327329425980972290643481183801308949609 : Int) * 1109932114270741472302926043221195750208608492052955278549428521687029514494995819286682145475743771674870126821641142133340714715527029719040000000000 * 1283044261384 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogP6) / ((1 : Rat) - (q11EdgeS002G006082P05LogY ^ 2))))) + ((q11EdgeS002G006082P05LogUp - q11EdgeS002G006082P05LogDown) / q11EdgeS002G006082P05LogDown)) = N3.frac (171339639897468622944340447447244241093530547584821289825637804102967633811028897985895598217599551675256718168327329425980972290643481183801308949609) (1109932114270741472302926043221195750208608492052955278549428521687029514494995819286682145475743771674870126821641142133340714715527029719040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G006082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1109932114270741472302926043221195750208608492052955278549428521687029514494995819286682145475743771674870126821641142133340714715527029719040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (54195904017126048452291310704159948740654711526023206960421314535499488012450967738607526634557801351312017911212946393229527085719093248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((171339639897468622944340447447244241093530547584821289825637804102967633811028897985895598217599551675256718168327329425980972290643481183801308949609 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1109932114270741472302926043221195750208608492052955278549428521687029514494995819286682145475743771674870126821641142133340714715527029719040000000000) * (54195904017126048452291310704159948740654711526023206960421314535499488012450967738607526634557801351312017911212946393229527085719093248000000000000000000000 : Int) = (45931931421736919538011084335328173431488028874115506442778472266141460749175900346066781687185485908656653246345788443642286274673238630992828406336881562789 : Int) * 1109932114270741472302926043221195750208608492052955278549428521687029514494995819286682145475743771674870126821641142133340714715527029719040000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogP6) / ((1 : Rat) - (q11EdgeS002G006082P05LogY ^ 2))))) + ((q11EdgeS002G006082P05LogUp - q11EdgeS002G006082P05LogDown) / q11EdgeS002G006082P05LogDown)) + ((q11EdgeS002G006082P05LogK : Rat) * L2.hi)) = N3.frac (45931931421736919538011084335328173431488028874115506442778472266141460749175900346066781687185485908656653246345788443642286274673238630992828406336881562789) (54195904017126048452291310704159948740654711526023206960421314535499488012450967738607526634557801351312017911212946393229527085719093248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (54195904017126048452291310704159948740654711526023206960421314535499488012450967738607526634557801351312017911212946393229527085719093248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (931854419632 : Int) * 54195904017126048452291310704159948740654711526023206960421314535499488012450967738607526634557801351312017911212946393229527085719093248000000000000000000000 ≤ (45931931421693946077686169049017292141907394601778435376761289749441692580362636409317270202257290172904918527813745906282664835600806978992342382780908563291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51741262062059105944954534298667531263826198530402684713417533159466318862403361039891734388649668593024225537280541933888762414721564794551248000304929570816 rfl
  have hInt114 : (45931931421693946077686169049017292141907394601778435376761289749441692580362636409317270202257290172904918527813745906282664835600806978992342382780908563291 : Int) * 1099511627776 < ((931854419632 : Int)+1) * 54195904017126048452291310704159948740654711526023206960421314535499488012450967738607526634557801351312017911212946393229527085719093248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2454641955066942507336776405492417476828512995620522247003781376033169150047606698715792245908132758287792373932404459340764670997528453448751999695070429183 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogP6) / ((1 : Rat) - (q11EdgeS002G006082P05LogY ^ 2))))) + ((q11EdgeS002G006082P05LogK : Rat) * L2.lo))) = N3.frac (931854419632) 1099511627776 := root129_rdn_cert (931854419632 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (54195904017126048452291310704159948740654711526023206960421314535499488012450967738607526634557801351312017911212946393229527085719093248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((931854419634 : Int)-1) * 54195904017126048452291310704159948740654711526023206960421314535499488012450967738607526634557801351312017911212946393229527085719093248000000000000000000000 < (45931931421736919538011084335328173431488028874115506442778472266141460749175900346066781687185485908656653246345788443642286274673238630992828406336881562789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44795177357948017793645400282412799707037782549123383874846621397669420124925672467491591649223666630611491092418257110336168586561626049716600525856140427263 rfl
  have hInt118 : (45931931421736919538011084335328173431488028874115506442778472266141460749175900346066781687185485908656653246345788443642286274673238630992828406336881562789 : Int) * 1099511627776 ≤ (931854419634 : Int) * 54195904017126048452291310704159948740654711526023206960421314535499488012450967738607526634557801351312017911212946393229527085719093248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9400726659178030658645910421747149033616928976899823085574693137830067887525295271115934985334134720700526818794689282893358499157467198283399474143859572736 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogP6) / ((1 : Rat) - (q11EdgeS002G006082P05LogY ^ 2))))) + ((q11EdgeS002G006082P05LogUp - q11EdgeS002G006082P05LogDown) / q11EdgeS002G006082P05LogDown)) + ((q11EdgeS002G006082P05LogK : Rat) * L2.hi))) = N3.frac (931854419634) 1099511627776 := root129_rup_cert (931854419634 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G006082P05LogPositive.lo = N3.frac (58240901227) (68719476736) := rfl
  have hBridge121 : q11EdgeS002G006082P05LogPositive.hi = N3.frac (465927209817) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (931854419632 : Int) * 68719476736 = (58240901227 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogP6) / ((1 : Rat) - (q11EdgeS002G006082P05LogY ^ 2))))) + ((q11EdgeS002G006082P05LogK : Rat) * L2.lo))) = q11EdgeS002G006082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (931854419634 : Int) * 549755813888 = (465927209817 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P05LogY * q11EdgeS002G006082P05LogP6) / ((1 : Rat) - (q11EdgeS002G006082P05LogY ^ 2))))) + ((q11EdgeS002G006082P05LogUp - q11EdgeS002G006082P05LogDown) / q11EdgeS002G006082P05LogDown)) + ((q11EdgeS002G006082P05LogK : Rat) * L2.hi))) = q11EdgeS002G006082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G006082P05LogValue : QI := ⟨((58240901227 : Rat) / 68719476736), ((465927209817 : Rat) / 549755813888)⟩
theorem q11EdgeS002G006082P05LogValue_exact : logI q11EdgeS002G006082P05LogArgument = q11EdgeS002G006082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082P05LogArgument q11EdgeS002G006082P05LogK q11EdgeS002G006082P05LogPositive q11EdgeS002G006082P05LogValue q11EdgeS002G006082P05LogK_exact q11EdgeS002G006082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P05LogArgument = N3.frac (919724688716566767653440742736016411301209) (394081490417644418386395322020868506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (394081490417644418386395322020868506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394081490417644418386395322020868506249999 rfl
  have hInt7 : (0 : Int) * 394081490417644418386395322020868506250000 < (919724688716566767653440742736016411301209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 919724688716566767653440742736016411301208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P05LogPositive.lo = N3.frac (58240901227) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G006082P05LogPositive.hi = N3.frac (465927209817) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G006082P05LogValue.lo = N3.frac (58240901227) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G006082P05LogValue.hi = N3.frac (465927209817) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (58240901227 : Int) * 68719476736 = (58240901227 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G006082P05LogPositive.lo = q11EdgeS002G006082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (465927209817 : Int) * 549755813888 = (465927209817 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G006082P05LogPositive.hi = q11EdgeS002G006082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082P05AtanMagnitude : Rat := ((954296368406028789797 : Rat) / 95095372987500000000)
def q11EdgeS002G006082P05AtanReduced : Rat := ((95095372987500000000 : Rat) / 954296368406028789797)
def q11EdgeS002G006082P05AtanRatio : Rat := ((95095372987500000000 : Rat) / 954296368406028789797)
def q11EdgeS002G006082P05AtanDown : Rat := ((6847877125 : Rat) / 68719476736)
def q11EdgeS002G006082P05AtanUp : Rat := ((109566034001 : Rat) / 1099511627776)
def q11EdgeS002G006082P05AtanIndex : Nat := 0
theorem q11EdgeS002G006082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082P05AtanArgument = q11EdgeS002G006082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082P05AtanArgument = N3.frac (954296368406028789797) (95095372987500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (95095372987500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95095372987499999999 rfl
  have hInt5 : (0 : Int) * 95095372987500000000 ≤ (954296368406028789797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954296368406028789797 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082P05AtanMagnitude = N3.frac (954296368406028789797) (95095372987500000000) := rfl
  have hInt8 : (95095372987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95095372987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (954296368406028789797 : Int) * 95095372987500000000 = (954296368406028789797 : Int) * 95095372987500000000 := rfl
  have hBridge11 : q11EdgeS002G006082P05AtanArgument = q11EdgeS002G006082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082P05AtanMagnitude = q11EdgeS002G006082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G006082P05AtanMagnitude = N3.frac (954296368406028789797) (95095372987500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (95095372987500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95095372987499999999 rfl
  have hInt5 : (1 : Int) * 95095372987500000000 < (954296368406028789797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859200995418528789796 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (95095372987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (954296368406028789797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (954296368406028789797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 95095372987500000000 * (954296368406028789797 : Int) = (95095372987500000000 : Int) * 1 * (954296368406028789797 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082P05AtanMagnitude) = N3.frac (95095372987500000000) (954296368406028789797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082P05AtanReduced = N3.frac (95095372987500000000) (954296368406028789797) := rfl
  have hInt14 : (954296368406028789797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (954296368406028789797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (95095372987500000000 : Int) * 954296368406028789797 = (95095372987500000000 : Int) * 954296368406028789797 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082P05AtanMagnitude) = q11EdgeS002G006082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082P05AtanIndex_exact : atIdx q11EdgeS002G006082P05AtanReduced = q11EdgeS002G006082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G006082P05AtanReduced = N3.frac (95095372987500000000) (954296368406028789797) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (954296368406028789797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954296368406028789796 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (95095372987500000000 : Int) * 8 < (1 : Int) * 954296368406028789797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193533384506028789796 rfl
  have hBridge13 : q11EdgeS002G006082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082P05AtanIndex]
theorem q11EdgeS002G006082P05AtanRatio_exact : (q11EdgeS002G006082P05AtanReduced - (q11EdgeS002G006082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082P05AtanReduced * ((q11EdgeS002G006082P05AtanIndex : Rat) / 4)) = q11EdgeS002G006082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G006082P05AtanReduced = N3.frac (95095372987500000000) (954296368406028789797) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (954296368406028789797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (954296368406028789797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((95095372987500000000 : Int) * 1 - (0 : Int) * 954296368406028789797) * (954296368406028789797 : Int) = (95095372987500000000 : Int) * 954296368406028789797 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082P05AtanReduced - ((q11EdgeS002G006082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (95095372987500000000) (954296368406028789797) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (954296368406028789797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95095372987500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 954296368406028789797 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082P05AtanReduced * ((q11EdgeS002G006082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082P05AtanReduced * ((q11EdgeS002G006082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (954296368406028789797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (954296368406028789797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (95095372987500000000 : Int) * 1 * (954296368406028789797 : Int) = (95095372987500000000 : Int) * 954296368406028789797 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P05AtanReduced - ((q11EdgeS002G006082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P05AtanReduced * ((q11EdgeS002G006082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (95095372987500000000) (954296368406028789797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082P05AtanRatio = N3.frac (95095372987500000000) (954296368406028789797) := rfl
  have hInt35 : (954296368406028789797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (954296368406028789797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (95095372987500000000 : Int) * 954296368406028789797 = (95095372987500000000 : Int) * 954296368406028789797 := rfl
  have hBridge38 : ((q11EdgeS002G006082P05AtanReduced - ((q11EdgeS002G006082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P05AtanReduced * ((q11EdgeS002G006082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082P05AtanDown_exact : rdn q11EdgeS002G006082P05AtanRatio = q11EdgeS002G006082P05AtanDown := by
  have hBridge1 : q11EdgeS002G006082P05AtanRatio = N3.frac (95095372987500000000) (954296368406028789797) := rfl
  have hInt2 : 0 < (954296368406028789797 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (109566034000 : Int) * 954296368406028789797 ≤ (95095372987500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 600508912923044902000 rfl
  have hInt4 : (95095372987500000000 : Int) * 1099511627776 < ((109566034000 : Int)+1) * 954296368406028789797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353787455482983887796 rfl
  have hBridge5 : (rdn q11EdgeS002G006082P05AtanRatio) = N3.frac (109566034000) 1099511627776 := root129_rdn_cert (109566034000 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109566034000 : Int) * 68719476736 = (6847877125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082P05AtanRatio) = q11EdgeS002G006082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082P05AtanUp_exact : rup q11EdgeS002G006082P05AtanRatio = q11EdgeS002G006082P05AtanUp := by
  have hBridge1 : q11EdgeS002G006082P05AtanRatio = N3.frac (95095372987500000000) (954296368406028789797) := rfl
  have hInt2 : 0 < (954296368406028789797 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((109566034001 : Int)-1) * 954296368406028789797 < (95095372987500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 600508912923044901999 rfl
  have hInt4 : (95095372987500000000 : Int) * 1099511627776 ≤ (109566034001 : Int) * 954296368406028789797 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353787455482983887797 rfl
  have hBridge5 : (rup q11EdgeS002G006082P05AtanRatio) = N3.frac (109566034001) 1099511627776 := root129_rup_cert (109566034001 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P05AtanUp = N3.frac (109566034001) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109566034001 : Int) * 1099511627776 = (109566034001 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082P05AtanRatio) = q11EdgeS002G006082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082P05AtanH0 : Rat := ((1622184686650991515442216141944567272816034069016928358291619564996386869325363441456798977585517032866179703993 : Rat) / (693 * 2 ^ 360))
def q11EdgeS002G006082P05AtanH1 : Rat := ((114202015623335509976452754742992188086897630106023136507420472719991719851097444243145311 : Rat) / (693 * 2 ^ 288))
def q11EdgeS002G006082P05AtanH2 : Rat := ((72467733330763828336041989414875474004176963578188947632812542510573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G006082P05AtanH3 : Rat := ((2190860821357705701905925079670732162268420559 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G006082P05AtanH4 : Rat := ((51523990521494212960031 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G006082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P05AtanP1 : Rat := ((46893421119098265625 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G006082P05AtanP2 : Rat := ((2198992944253091234830303124883056640625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G006082P05AtanP3 : Rat := ((103118302172785983608462745105935444182263654972076416015625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G006082P05AtanP4 : Rat := ((4835569968874878815224222391145912397404258600925920314039554655551910400390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G006082P05AtanP5 : Rat := ((226756418901314585207623969510891674755365728605123122457975175624372018883422948420047760009765625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G006082P05AtanP6 : Rat := ((10633384242997998508064018342709702685623515131067435777690999092431945308287786170118006670396425761282444000244140625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G006082P05AtanH6_exact : hsum (-q11EdgeS002G006082P05AtanDown ^ 2) 6 0 = q11EdgeS002G006082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6847877125 : Int) * (6847877125 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05AtanDown ^ 2) = (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) := pow_two q11EdgeS002G006082P05AtanDown
  have hBridge8 : (q11EdgeS002G006082P05AtanDown ^ 2) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P05AtanDown ^ 2)) = N3.frac (-46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082P05AtanH5_exact : hsum (-q11EdgeS002G006082P05AtanDown ^ 2) 5 1 = q11EdgeS002G006082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6847877125 : Int) * (6847877125 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05AtanDown ^ 2) = (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) := pow_two q11EdgeS002G006082P05AtanDown
  have hBridge8 : (q11EdgeS002G006082P05AtanDown ^ 2) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P05AtanDown ^ 2)) = N3.frac (-46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-46893421119098265625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH6)) = q11EdgeS002G006082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P05AtanDown ^ 2) 5 0 q11EdgeS002G006082P05AtanH6 q11EdgeS002G006082P05AtanH5 q11EdgeS002G006082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dec1074f8f643f5f : q11EdgeS002G006082P05AtanH4 = N3.frac (51523990521494212960031) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanH4_exact : hsum (-q11EdgeS002G006082P05AtanDown ^ 2) 4 2 = q11EdgeS002G006082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6847877125 : Int) * (6847877125 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05AtanDown ^ 2) = (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) := pow_two q11EdgeS002G006082P05AtanDown
  have hBridge8 : (q11EdgeS002G006082P05AtanDown ^ 2) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P05AtanDown ^ 2)) = N3.frac (-46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P05AtanH4 = N3.frac (51523990521494212960031) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_dec1074f8f643f5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46893421119098265625 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-46893421119098265625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH5) = N3.frac (-46893421119098265625) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-46893421119098265625 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51523990521494212960031 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH5)) = N3.frac (51523990521494212960031) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51523990521494212960031 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51523990521494212960031 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH5)) = q11EdgeS002G006082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P05AtanDown ^ 2) 4 1 q11EdgeS002G006082P05AtanH5 q11EdgeS002G006082P05AtanH4 q11EdgeS002G006082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_868227e53525f53c : q11EdgeS002G006082P05AtanH3 = N3.frac (2190860821357705701905925079670732162268420559) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanH3_exact : hsum (-q11EdgeS002G006082P05AtanDown ^ 2) 3 3 = q11EdgeS002G006082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6847877125 : Int) * (6847877125 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05AtanDown ^ 2) = (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) := pow_two q11EdgeS002G006082P05AtanDown
  have hBridge8 : (q11EdgeS002G006082P05AtanDown ^ 2) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P05AtanDown ^ 2)) = N3.frac (-46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P05AtanH3 = N3.frac (2190860821357705701905925079670732162268420559) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_868227e53525f53c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P05AtanH4 = N3.frac (51523990521494212960031) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_dec1074f8f643f5f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-46893421119098265625 : Int) * (51523990521494212960031 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2416136185260855586587289903065089546234375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH4) = N3.frac (-2416136185260855586587289903065089546234375) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2416136185260855586587289903065089546234375 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2190860821357705701905925079670732162268420559 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH4)) = N3.frac (2190860821357705701905925079670732162268420559) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2190860821357705701905925079670732162268420559 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2190860821357705701905925079670732162268420559 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH4)) = q11EdgeS002G006082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P05AtanDown ^ 2) 3 2 q11EdgeS002G006082P05AtanH4 q11EdgeS002G006082P05AtanH3 q11EdgeS002G006082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2a15b37fe3f1a127 : q11EdgeS002G006082P05AtanH2 = N3.frac (72467733330763828336041989414875474004176963578188947632812542510573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanH2_exact : hsum (-q11EdgeS002G006082P05AtanDown ^ 2) 2 4 = q11EdgeS002G006082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6847877125 : Int) * (6847877125 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05AtanDown ^ 2) = (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) := pow_two q11EdgeS002G006082P05AtanDown
  have hBridge8 : (q11EdgeS002G006082P05AtanDown ^ 2) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P05AtanDown ^ 2)) = N3.frac (-46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P05AtanH2 = N3.frac (72467733330763828336041989414875474004176963578188947632812542510573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_2a15b37fe3f1a127
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P05AtanH3 = N3.frac (2190860821357705701905925079670732162268420559) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_868227e53525f53c
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-46893421119098265625 : Int) * (2190860821357705701905925079670732162268420559 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-102736959109260409123040753981627118563467506878317293284992984375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH3) = N3.frac (-102736959109260409123040753981627118563467506878317293284992984375) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-102736959109260409123040753981627118563467506878317293284992984375 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72467733330763828336041989414875474004176963578188947632812542510573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH3)) = N3.frac (72467733330763828336041989414875474004176963578188947632812542510573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72467733330763828336041989414875474004176963578188947632812542510573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72467733330763828336041989414875474004176963578188947632812542510573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH3)) = q11EdgeS002G006082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P05AtanDown ^ 2) 2 3 q11EdgeS002G006082P05AtanH3 q11EdgeS002G006082P05AtanH2 q11EdgeS002G006082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_926a091aae5db366 : q11EdgeS002G006082P05AtanH1 = N3.frac (114202015623335509976452754742992188086897630106023136507420472719991719851097444243145311) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanH1_exact : hsum (-q11EdgeS002G006082P05AtanDown ^ 2) 1 5 = q11EdgeS002G006082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6847877125 : Int) * (6847877125 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05AtanDown ^ 2) = (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) := pow_two q11EdgeS002G006082P05AtanDown
  have hBridge8 : (q11EdgeS002G006082P05AtanDown ^ 2) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P05AtanDown ^ 2)) = N3.frac (-46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P05AtanH1 = N3.frac (114202015623335509976452754742992188086897630106023136507420472719991719851097444243145311) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_926a091aae5db366
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P05AtanH2 = N3.frac (72467733330763828336041989414875474004176963578188947632812542510573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_2a15b37fe3f1a127
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-46893421119098265625 : Int) * (72467733330763828336041989414875474004176963578188947632812542510573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-679651987325204361440544578923425976307740728164186221326705942328123958797765504990625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH2) = N3.frac (-679651987325204361440544578923425976307740728164186221326705942328123958797765504990625) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-679651987325204361440544578923425976307740728164186221326705942328123958797765504990625 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114202015623335509976452754742992188086897630106023136507420472719991719851097444243145311 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH2)) = N3.frac (114202015623335509976452754742992188086897630106023136507420472719991719851097444243145311) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114202015623335509976452754742992188086897630106023136507420472719991719851097444243145311 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114202015623335509976452754742992188086897630106023136507420472719991719851097444243145311 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH2)) = q11EdgeS002G006082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P05AtanDown ^ 2) 1 4 q11EdgeS002G006082P05AtanH2 q11EdgeS002G006082P05AtanH1 q11EdgeS002G006082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e994e5caec70f8aa : q11EdgeS002G006082P05AtanH0 = N3.frac (1622184686650991515442216141944567272816034069016928358291619564996386869325363441456798977585517032866179703993) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanH0_exact : hsum (-q11EdgeS002G006082P05AtanDown ^ 2) 0 6 = q11EdgeS002G006082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6847877125 : Int) * (6847877125 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P05AtanDown ^ 2) = (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) := pow_two q11EdgeS002G006082P05AtanDown
  have hBridge8 : (q11EdgeS002G006082P05AtanDown ^ 2) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P05AtanDown ^ 2)) = N3.frac (-46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P05AtanH0 = N3.frac (1622184686650991515442216141944567272816034069016928358291619564996386869325363441456798977585517032866179703993) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e994e5caec70f8aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P05AtanH1 = N3.frac (114202015623335509976452754742992188086897630106023136507420472719991719851097444243145311) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_926a091aae5db366
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-46893421119098265625 : Int) * (114202015623335509976452754742992188086897630106023136507420472719991719851097444243145311 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-5355323211274911485193911630443287155313937376537312108533078275433985079060209863544428295127678334951234375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH1) = N3.frac (-5355323211274911485193911630443287155313937376537312108533078275433985079060209863544428295127678334951234375) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-5355323211274911485193911630443287155313937376537312108533078275433985079060209863544428295127678334951234375 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1622184686650991515442216141944567272816034069016928358291619564996386869325363441456798977585517032866179703993 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH1)) = N3.frac (1622184686650991515442216141944567272816034069016928358291619564996386869325363441456798977585517032866179703993) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1622184686650991515442216141944567272816034069016928358291619564996386869325363441456798977585517032866179703993 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1622184686650991515442216141944567272816034069016928358291619564996386869325363441456798977585517032866179703993 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P05AtanDown ^ 2)) * q11EdgeS002G006082P05AtanH1)) = q11EdgeS002G006082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P05AtanDown ^ 2) 0 5 q11EdgeS002G006082P05AtanH1 q11EdgeS002G006082P05AtanH0 q11EdgeS002G006082P05AtanH1_exact hBridge33
theorem q11EdgeS002G006082P05AtanP0_exact : (q11EdgeS002G006082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G006082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8ed6cd398315381d : q11EdgeS002G006082P05AtanP1 = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanP1_exact : (q11EdgeS002G006082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G006082P05AtanP1 = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8ed6cd398315381d
  have hBridge2 : q11EdgeS002G006082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6847877125 : Int) * (6847877125 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P05AtanDown ^ 2) = (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) := pow_two q11EdgeS002G006082P05AtanDown
  have hBridge10 : (q11EdgeS002G006082P05AtanDown ^ 2) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (46893421119098265625 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P05AtanP0 * (q11EdgeS002G006082P05AtanDown ^ 2)) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46893421119098265625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (46893421119098265625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P05AtanP0 * (q11EdgeS002G006082P05AtanDown ^ 2)) = q11EdgeS002G006082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P05AtanDown ^ 2) 0 q11EdgeS002G006082P05AtanP0 q11EdgeS002G006082P05AtanP1 q11EdgeS002G006082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f45e28e84408a2b4 : q11EdgeS002G006082P05AtanP2 = N3.frac (2198992944253091234830303124883056640625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanP2_exact : (q11EdgeS002G006082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G006082P05AtanP2 = N3.frac (2198992944253091234830303124883056640625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f45e28e84408a2b4
  have hBridge2 : q11EdgeS002G006082P05AtanP1 = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8ed6cd398315381d
  have hBridge3 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6847877125 : Int) * (6847877125 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P05AtanDown ^ 2) = (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) := pow_two q11EdgeS002G006082P05AtanDown
  have hBridge10 : (q11EdgeS002G006082P05AtanDown ^ 2) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46893421119098265625 : Int) * (46893421119098265625 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2198992944253091234830303124883056640625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P05AtanP1 * (q11EdgeS002G006082P05AtanDown ^ 2)) = N3.frac (2198992944253091234830303124883056640625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2198992944253091234830303124883056640625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2198992944253091234830303124883056640625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P05AtanP1 * (q11EdgeS002G006082P05AtanDown ^ 2)) = q11EdgeS002G006082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P05AtanDown ^ 2) 1 q11EdgeS002G006082P05AtanP1 q11EdgeS002G006082P05AtanP2 q11EdgeS002G006082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_af8f0f070a682bca : q11EdgeS002G006082P05AtanP3 = N3.frac (103118302172785983608462745105935444182263654972076416015625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanP3_exact : (q11EdgeS002G006082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G006082P05AtanP3 = N3.frac (103118302172785983608462745105935444182263654972076416015625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_af8f0f070a682bca
  have hBridge2 : q11EdgeS002G006082P05AtanP2 = N3.frac (2198992944253091234830303124883056640625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f45e28e84408a2b4
  have hBridge3 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6847877125 : Int) * (6847877125 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P05AtanDown ^ 2) = (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) := pow_two q11EdgeS002G006082P05AtanDown
  have hBridge10 : (q11EdgeS002G006082P05AtanDown ^ 2) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2198992944253091234830303124883056640625 : Int) * (46893421119098265625 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (103118302172785983608462745105935444182263654972076416015625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P05AtanP2 * (q11EdgeS002G006082P05AtanDown ^ 2)) = N3.frac (103118302172785983608462745105935444182263654972076416015625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103118302172785983608462745105935444182263654972076416015625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (103118302172785983608462745105935444182263654972076416015625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P05AtanP2 * (q11EdgeS002G006082P05AtanDown ^ 2)) = q11EdgeS002G006082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P05AtanDown ^ 2) 2 q11EdgeS002G006082P05AtanP2 q11EdgeS002G006082P05AtanP3 q11EdgeS002G006082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_90a0aa5cadcb9390 : q11EdgeS002G006082P05AtanP4 = N3.frac (4835569968874878815224222391145912397404258600925920314039554655551910400390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanP4_exact : (q11EdgeS002G006082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G006082P05AtanP4 = N3.frac (4835569968874878815224222391145912397404258600925920314039554655551910400390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_90a0aa5cadcb9390
  have hBridge2 : q11EdgeS002G006082P05AtanP3 = N3.frac (103118302172785983608462745105935444182263654972076416015625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_af8f0f070a682bca
  have hBridge3 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6847877125 : Int) * (6847877125 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P05AtanDown ^ 2) = (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) := pow_two q11EdgeS002G006082P05AtanDown
  have hBridge10 : (q11EdgeS002G006082P05AtanDown ^ 2) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103118302172785983608462745105935444182263654972076416015625 : Int) * (46893421119098265625 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (4835569968874878815224222391145912397404258600925920314039554655551910400390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P05AtanP3 * (q11EdgeS002G006082P05AtanDown ^ 2)) = N3.frac (4835569968874878815224222391145912397404258600925920314039554655551910400390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4835569968874878815224222391145912397404258600925920314039554655551910400390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (4835569968874878815224222391145912397404258600925920314039554655551910400390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P05AtanP3 * (q11EdgeS002G006082P05AtanDown ^ 2)) = q11EdgeS002G006082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P05AtanDown ^ 2) 3 q11EdgeS002G006082P05AtanP3 q11EdgeS002G006082P05AtanP4 q11EdgeS002G006082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_890230137d3ae110 : q11EdgeS002G006082P05AtanP5 = N3.frac (226756418901314585207623969510891674755365728605123122457975175624372018883422948420047760009765625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanP5_exact : (q11EdgeS002G006082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G006082P05AtanP5 = N3.frac (226756418901314585207623969510891674755365728605123122457975175624372018883422948420047760009765625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_890230137d3ae110
  have hBridge2 : q11EdgeS002G006082P05AtanP4 = N3.frac (4835569968874878815224222391145912397404258600925920314039554655551910400390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_90a0aa5cadcb9390
  have hBridge3 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6847877125 : Int) * (6847877125 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P05AtanDown ^ 2) = (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) := pow_two q11EdgeS002G006082P05AtanDown
  have hBridge10 : (q11EdgeS002G006082P05AtanDown ^ 2) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4835569968874878815224222391145912397404258600925920314039554655551910400390625 : Int) * (46893421119098265625 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (226756418901314585207623969510891674755365728605123122457975175624372018883422948420047760009765625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P05AtanP4 * (q11EdgeS002G006082P05AtanDown ^ 2)) = N3.frac (226756418901314585207623969510891674755365728605123122457975175624372018883422948420047760009765625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226756418901314585207623969510891674755365728605123122457975175624372018883422948420047760009765625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (226756418901314585207623969510891674755365728605123122457975175624372018883422948420047760009765625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P05AtanP4 * (q11EdgeS002G006082P05AtanDown ^ 2)) = q11EdgeS002G006082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P05AtanDown ^ 2) 4 q11EdgeS002G006082P05AtanP4 q11EdgeS002G006082P05AtanP5 q11EdgeS002G006082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8f4932e314fa7e7a : q11EdgeS002G006082P05AtanP6 = N3.frac (10633384242997998508064018342709702685623515131067435777690999092431945308287786170118006670396425761282444000244140625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanP6_exact : (q11EdgeS002G006082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G006082P05AtanP6 = N3.frac (10633384242997998508064018342709702685623515131067435777690999092431945308287786170118006670396425761282444000244140625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_8f4932e314fa7e7a
  have hBridge2 : q11EdgeS002G006082P05AtanP5 = N3.frac (226756418901314585207623969510891674755365728605123122457975175624372018883422948420047760009765625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_890230137d3ae110
  have hBridge3 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6847877125 : Int) * (6847877125 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46893421119098265625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P05AtanDown ^ 2) = (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanDown) := pow_two q11EdgeS002G006082P05AtanDown
  have hBridge10 : (q11EdgeS002G006082P05AtanDown ^ 2) = N3.frac (46893421119098265625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226756418901314585207623969510891674755365728605123122457975175624372018883422948420047760009765625 : Int) * (46893421119098265625 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (10633384242997998508064018342709702685623515131067435777690999092431945308287786170118006670396425761282444000244140625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P05AtanP5 * (q11EdgeS002G006082P05AtanDown ^ 2)) = N3.frac (10633384242997998508064018342709702685623515131067435777690999092431945308287786170118006670396425761282444000244140625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10633384242997998508064018342709702685623515131067435777690999092431945308287786170118006670396425761282444000244140625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (10633384242997998508064018342709702685623515131067435777690999092431945308287786170118006670396425761282444000244140625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P05AtanP5 * (q11EdgeS002G006082P05AtanDown ^ 2)) = q11EdgeS002G006082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P05AtanDown ^ 2) 5 q11EdgeS002G006082P05AtanP5 q11EdgeS002G006082P05AtanP6 q11EdgeS002G006082P05AtanP5_exact hBridge19
def q11EdgeS002G006082P05AtanSeries : QI := ⟨((681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375 : Rat) / (9009 * 2 ^ 468)), ((681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS002G006082P05AtanShifted : QI := ⟨((681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375 : Rat) / (9009 * 2 ^ 468)), ((681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS002G006082P05AtanPositive : QI := ⟨((963534749766872765580367448177023356641863543940212434825585221649055318964374123349499267947731478969541480280534358980079956470179882901029597131994621867767 : Rat) / (859165191650390625 * 2 ^ 468)), ((963534749767477935685309668509013381287202304794914245689915664984959711938441491728862894024770759430312315474170435588426688222748943976196162126683548616969 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS002G006082P05AtanValue : QI := ⟨((1617903312669 : Rat) / 1099511627776), ((1617903312671 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_612312e1383cecb3 : q11EdgeS002G006082P05AtanSeries.lo = N3.frac (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aac1143afe73d831 : q11EdgeS002G006082P05AtanSeries.hi = N3.frac (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanSeries_exact : atser q11EdgeS002G006082P05AtanRatio = q11EdgeS002G006082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082P05AtanRatio q11EdgeS002G006082P05AtanDown q11EdgeS002G006082P05AtanUp q11EdgeS002G006082P05AtanH0 q11EdgeS002G006082P05AtanP6 q11EdgeS002G006082P05AtanSeries
    q11EdgeS002G006082P05AtanDown_exact q11EdgeS002G006082P05AtanUp_exact q11EdgeS002G006082P05AtanH0_exact q11EdgeS002G006082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P05AtanDown = N3.frac (6847877125) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G006082P05AtanUp = N3.frac (109566034001) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G006082P05AtanH0 = N3.frac (1622184686650991515442216141944567272816034069016928358291619564996386869325363441456798977585517032866179703993) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e994e5caec70f8aa
  have hBridge7 : q11EdgeS002G006082P05AtanP6 = N3.frac (10633384242997998508064018342709702685623515131067435777690999092431945308287786170118006670396425761282444000244140625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_8f4932e314fa7e7a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (6847877125 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6847877125 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (6847877125 : Int) * (1622184686650991515442216141944567272816034069016928358291619564996386869325363441456798977585517032866179703993 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (11108521408242617657165836177727955245540554034441694942508985698341208350103520493063290394331249820662185181112935860125 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanH0) = N3.frac (11108521408242617657165836177727955245540554034441694942508985698341208350103520493063290394331249820662185181112935860125) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6847877125 : Int) * (10633384242997998508064018342709702685623515131067435777690999092431945308287786170118006670396425761282444000244140625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (72816108718961435404155719244622183536432335628128070294456778003460478895875003831242456428805098652446758933365345001220703125 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanP6) = N3.frac (72816108718961435404155719244622183536432335628128070294456778003460478895875003831242456428805098652446758933365345001220703125) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (72816108718961435404155719244622183536432335628128070294456778003460478895875003831242456428805098652446758933365345001220703125 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (72816108718961435404155719244622183536432335628128070294456778003460478895875003831242456428805098652446758933365345001220703125 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanP6) / (13 : Rat)) = N3.frac (72816108718961435404155719244622183536432335628128070294456778003460478895875003831242456428805098652446758933365345001220703125) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((11108521408242617657165836177727955245540554034441694942508985698341208350103520493063290394331249820662185181112935860125 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (72816108718961435404155719244622183536432335628128070294456778003460478895875003831242456428805098652446758933365345001220703125 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanH0) - ((q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanP6) / (13 : Rat))) = N3.frac (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((11108521408242617657165836177727955245540554034441694942508985698341208350103520493063290394331249820662185181112935860125 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (72816108718961435404155719244622183536432335628128070294456778003460478895875003831242456428805098652446758933365345001220703125 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (681960619242873493650109941878051743960994644823032197181755531996643268528396344466755653812202217467936498552415766720771332876784359420801625 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanH0) + ((q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanP6) / (13 : Rat))) = N3.frac (681960619242873493650109941878051743960994644823032197181755531996643268528396344466755653812202217467936498552415766720771332876784359420801625) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((109566034001 : Int) * 68719476736 - (6847877125 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G006082P05AtanUp - q11EdgeS002G006082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((681960619242873493650109941878051743960994644823032197181755531996643268528396344466755653812202217467936498552415766720771332876784359420801625 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanH0) + ((q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P05AtanUp - q11EdgeS002G006082P05AtanDown)) = N3.frac (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082P05AtanSeries.lo = N3.frac (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_612312e1383cecb3
  have hBridge52 : q11EdgeS002G006082P05AtanSeries.hi = N3.frac (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aac1143afe73d831
  have hInt53 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanH0) - ((q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanP6) / (13 : Rat))) = q11EdgeS002G006082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanH0) + ((q11EdgeS002G006082P05AtanDown * q11EdgeS002G006082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P05AtanUp - q11EdgeS002G006082P05AtanDown)) = q11EdgeS002G006082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a27cd479e5de3c42 : q11EdgeS002G006082P05AtanShifted.lo = N3.frac (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d5534f0d3b62e62 : q11EdgeS002G006082P05AtanShifted.hi = N3.frac (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanShifted_exact : atanS q11EdgeS002G006082P05AtanReduced = q11EdgeS002G006082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082P05AtanReduced q11EdgeS002G006082P05AtanRatio q11EdgeS002G006082P05AtanIndex q11EdgeS002G006082P05AtanSeries q11EdgeS002G006082P05AtanShifted
    q11EdgeS002G006082P05AtanIndex_exact q11EdgeS002G006082P05AtanRatio_exact q11EdgeS002G006082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P05AtanSeries.lo = N3.frac (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_612312e1383cecb3
  have hBridge5 : q11EdgeS002G006082P05AtanSeries.hi = N3.frac (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aac1143afe73d831
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375 : Int) * 1) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375 : Int) * 1 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082P05AtanSeries.lo) = N3.frac (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729 : Int) * 1) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729 : Int) * 1 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082P05AtanSeries.hi) = N3.frac (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082P05AtanShifted.lo = N3.frac (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a27cd479e5de3c42
  have hBridge17 : q11EdgeS002G006082P05AtanShifted.hi = N3.frac (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d5534f0d3b62e62
  have hInt18 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082P05AtanSeries.lo) = q11EdgeS002G006082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082P05AtanSeries.hi) = q11EdgeS002G006082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_25c2d32295d36be5 : q11EdgeS002G006082P05AtanPositive.lo = N3.frac (963534749766872765580367448177023356641863543940212434825585221649055318964374123349499267947731478969541480280534358980079956470179882901029597131994621867767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1c6173d119831ed : q11EdgeS002G006082P05AtanPositive.hi = N3.frac (963534749767477935685309668509013381287202304794914245689915664984959711938441491728862894024770759430312315474170435588426688222748943976196162126683548616969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P05AtanPositive_exact : atanP q11EdgeS002G006082P05AtanMagnitude = q11EdgeS002G006082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082P05AtanMagnitude q11EdgeS002G006082P05AtanReduced q11EdgeS002G006082P05AtanShifted q11EdgeS002G006082P05AtanPositive
    q11EdgeS002G006082P05AtanReduced_exact q11EdgeS002G006082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P05AtanMagnitude = N3.frac (954296368406028789797) (95095372987500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (95095372987500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95095372987499999999 rfl
  have hInt7 : (1 : Int) * 95095372987500000000 < (954296368406028789797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859200995418528789796 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082P05AtanShifted.lo = N3.frac (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a27cd479e5de3c42
  have hBridge24 : q11EdgeS002G006082P05AtanShifted.hi = N3.frac (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d5534f0d3b62e62
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) - (681960619249118238968693547145537227307230905094096912584770714878070981163835625307260874121693999824084546917185616075659154071436166467760729 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (963534749766872765580367448177023356641863543940212434825585221649055318964374123349499267947731478969541480280534358980079956470179882901029597131994621867767 : Int) * 100000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P05AtanShifted.hi) = N3.frac (963534749766872765580367448177023356641863543940212434825585221649055318964374123349499267947731478969541480280534358980079956470179882901029597131994621867767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) - (681960619242772570523425461328581584134121598476650701964574946491215151434083548243005971056892115423326174685683475512889688508612667526270375 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (963534749767477935685309668509013381287202304794914245689915664984959711938441491728862894024770759430312315474170435588426688222748943976196162126683548616969 : Int) * 200000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P05AtanShifted.lo) = N3.frac (963534749767477935685309668509013381287202304794914245689915664984959711938441491728862894024770759430312315474170435588426688222748943976196162126683548616969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082P05AtanPositive.lo = N3.frac (963534749766872765580367448177023356641863543940212434825585221649055318964374123349499267947731478969541480280534358980079956470179882901029597131994621867767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_25c2d32295d36be5
  have hBridge46 : q11EdgeS002G006082P05AtanPositive.hi = N3.frac (963534749767477935685309668509013381287202304794914245689915664984959711938441491728862894024770759430312315474170435588426688222748943976196162126683548616969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c1c6173d119831ed
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (963534749766872765580367448177023356641863543940212434825585221649055318964374123349499267947731478969541480280534358980079956470179882901029597131994621867767 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (963534749766872765580367448177023356641863543940212434825585221649055318964374123349499267947731478969541480280534358980079956470179882901029597131994621867767 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P05AtanShifted.hi) = q11EdgeS002G006082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (963534749767477935685309668509013381287202304794914245689915664984959711938441491728862894024770759430312315474170435588426688222748943976196162126683548616969 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (963534749767477935685309668509013381287202304794914245689915664984959711938441491728862894024770759430312315474170435588426688222748943976196162126683548616969 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P05AtanShifted.lo) = q11EdgeS002G006082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082P05AtanValue_exact : atanI q11EdgeS002G006082P05AtanArgument = q11EdgeS002G006082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082P05AtanArgument q11EdgeS002G006082P05AtanMagnitude q11EdgeS002G006082P05AtanPositive q11EdgeS002G006082P05AtanValue
    q11EdgeS002G006082P05AtanMagnitude_exact q11EdgeS002G006082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P05AtanArgument = N3.frac (954296368406028789797) (95095372987500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (95095372987500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95095372987499999999 rfl
  have hInt7 : (0 : Int) * 95095372987500000000 ≤ (954296368406028789797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954296368406028789797 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P05AtanPositive.lo = N3.frac (963534749766872765580367448177023356641863543940212434825585221649055318964374123349499267947731478969541480280534358980079956470179882901029597131994621867767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_25c2d32295d36be5
  have hBridge10 : q11EdgeS002G006082P05AtanPositive.hi = N3.frac (963534749767477935685309668509013381287202304794914245689915664984959711938441491728862894024770759430312315474170435588426688222748943976196162126683548616969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c1c6173d119831ed
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1617903312669 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (963534749766872765580367448177023356641863543940212434825585221649055318964374123349499267947731478969541480280534358980079956470179882901029597131994621867767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 507410237531350017237618152891548831690068153542543631680536735746048219030051464728954793811407244762015838561162187203737483761316782175307819506099596296192 rfl
  have hInt13 : (963534749766872765580367448177023356641863543940212434825585221649055318964374123349499267947731478969541480280534358980079956470179882901029597131994621867767 : Int) * 1099511627776 < ((1617903312669 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 147398769186562230458267665634754453309127348300661208827057784695789715631308724395610723776622351451675117153923012496583838845902161415092180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS002G006082P05AtanPositive.lo) = N3.frac (1617903312669) 1099511627776 := root129_rdn_cert (1617903312669 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1617903312671 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (963534749767477935685309668509013381287202304794914245689915664984959711938441491728862894024770759430312315474170435588426688222748943976196162126683548616969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 517992797979831189195727457556023584990849738234186039784912879330200246647422870575649714337309964010155630647629244980249773766448406225830464283618725330943 rfl
  have hInt17 : (963534749767477935685309668509013381287202304794914245689915664984959711938441491728862894024770759430312315474170435588426688222748943976196162126683548616969 : Int) * 1099511627776 ≤ (1617903312671 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 136816208738081058500158360970279700008345763609018800722681641111637688013937318548915803250719632203535325067455954720071548840770537364569535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS002G006082P05AtanPositive.hi) = N3.frac (1617903312671) 1099511627776 := root129_rup_cert (1617903312671 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082P05AtanValue.lo = N3.frac (1617903312669) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G006082P05AtanValue.hi = N3.frac (1617903312671) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1617903312669 : Int) * 1099511627776 = (1617903312669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082P05AtanPositive.lo) = q11EdgeS002G006082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1617903312671 : Int) * 1099511627776 = (1617903312671 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082P05AtanPositive.hi) = q11EdgeS002G006082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082P05 : EV := ⟨⟨((-179516389555 : Rat) / 274877906944), ((-359032779109 : Rat) / 549755813888)⟩, ⟨((58240901227 : Rat) / 137438953472), ((465927209817 : Rat) / 1099511627776)⟩, ⟨((1617903312669 : Rat) / 1099511627776), ((1617903312671 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G006082P05AtU_exact : edge q11EdgeS002G006082P05U q11EdgeS002G006082Y = q11EdgeS002G006082P05 := by
  refine q11Edge082_exact q11EdgeS002G006082P05U q11EdgeS002G006082Y q11EdgeS002G006082P05LogArgument q11EdgeS002G006082P05AtanArgument q11EdgeS002G006082P05LogValue q11EdgeS002G006082P05AtanValue q11EdgeS002G006082P05
    q11EdgeS002G006082P05LogArgument_exact q11EdgeS002G006082P05AtanArgument_exact q11EdgeS002G006082P05LogValue_exact q11EdgeS002G006082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P05U = N3.frac (954296368406028789797) (627759102218075702500) := rfl
  have hBridge5 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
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
  have hInt17 : 0 < (627759102218075702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627759102218075702499 rfl
  have hInt18 : (0 : Int) * 627759102218075702500 ≤ (954296368406028789797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954296368406028789797 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082P05LogValue.lo = N3.frac (58240901227) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G006082P05LogValue.hi = N3.frac (465927209817) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (58240901227 : Int) * (137438953472 : Int) = (58240901227 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.lo) = N3.frac (58240901227) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (465927209817 : Int) * (1099511627776 : Int) = (465927209817 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.hi) = N3.frac (465927209817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082P05AtanValue.lo = N3.frac (1617903312669) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G006082P05AtanValue.hi = N3.frac (1617903312671) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((58240901227 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-79198052245 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.lo) - (1 : Rat)) = N3.frac (-79198052245) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17255710808274919694654242816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (954296368406028789797 : Int) * (-79198052245 : Int) * (17255710808274919694654242816000 : Int) = (-15115682728446887093463385788853 : Int) * 627759102218075702500 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.lo) - (1 : Rat))) = N3.frac (-15115682728446887093463385788853) (17255710808274919694654242816000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (1617903312669 : Int) * (4313927702068729923663560704 : Int) = (961594493599814932053984375 : Int) * 251103640887230281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082P05AtanValue.lo) = N3.frac (961594493599814932053984375) (4313927702068729923663560704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17255710808274919694654242816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17255710808274919694654242816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-15115682728446887093463385788853 : Int) * 4313927702068729923663560704 + (961594493599814932053984375 : Int) * 17255710808274919694654242816000) * (17255710808274919694654242816000 : Int) = (-11269304754047627365247448288853 : Int) * 17255710808274919694654242816000 * 4313927702068729923663560704 := rfl
  have hBridge57 : ((q11EdgeS002G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P05AtanValue.lo)) = N3.frac (-11269304754047627365247448288853) (17255710808274919694654242816000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((465927209817 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-633584417959 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.hi) - (1 : Rat)) = N3.frac (-633584417959) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (954296368406028789797 : Int) * (-633584417959 : Int) * (690228432330996787786169712640000 : Int) = (-604627309136921187370129402764323 : Int) * 627759102218075702500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.hi) - (1 : Rat))) = N3.frac (-604627309136921187370129402764323) (690228432330996787786169712640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (1617903312671 : Int) * (4313927702068729923663560704 : Int) = (961594493601003624216328125 : Int) * 251103640887230281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082P05AtanValue.hi) = N3.frac (961594493601003624216328125) (4313927702068729923663560704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-604627309136921187370129402764323 : Int) * 4313927702068729923663560704 + (961594493601003624216328125 : Int) * 690228432330996787786169712640000) * (690228432330996787786169712640000 : Int) = (-450772190160760607495516902764323 : Int) * 690228432330996787786169712640000 * 4313927702068729923663560704 := rfl
  have hBridge77 : ((q11EdgeS002G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P05AtanValue.hi)) = N3.frac (-450772190160760607495516902764323) (690228432330996787786169712640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17255710808274919694654242816000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-718065558220 : Int) * 17255710808274919694654242816000 ≤ (-11269304754047627365247448288853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95516773666856455316881539072 rfl
  have hInt80 : (-11269304754047627365247448288853 : Int) * 1099511627776 < ((-718065558220 : Int)+1) * 17255710808274919694654242816000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17160194034608063239337361276927 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P05AtanValue.lo))) = N3.frac (-718065558220) 1099511627776 := root129_rdn_cert (-718065558220 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690228432330996787786169712640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-718065558218 : Int)-1) * 690228432330996787786169712640000 < (-450772190160760607495516902764323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571969128717419533789724359524351 rfl
  have hInt84 : (-450772190160760607495516902764323 : Int) * 1099511627776 ≤ (-718065558218 : Int) * 690228432330996787786169712640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118259303613577253996445353115648 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P05AtanValue.hi))) = N3.frac (-718065558218) 1099511627776 := root129_rup_cert (-718065558218 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082P05.g.lo = N3.frac (-179516389555) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-718065558220 : Int) * 274877906944 = (-179516389555 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P05AtanValue.lo))) = q11EdgeS002G006082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082P05.g.hi = N3.frac (-359032779109) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-718065558218 : Int) * 549755813888 = (-359032779109 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P05AtanValue.hi))) = q11EdgeS002G006082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082P05.l.lo = N3.frac (58240901227) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (58240901227 : Int) * 137438953472 = (58240901227 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.lo) = q11EdgeS002G006082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082P05.l.hi = N3.frac (465927209817) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (465927209817 : Int) * 1099511627776 = (465927209817 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P05LogValue.hi) = q11EdgeS002G006082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082P05.a.lo = N3.frac (1617903312669) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1617903312669 : Int) * 1099511627776 = (1617903312669 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G006082P05AtanValue.lo = q11EdgeS002G006082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082P05.a.hi = N3.frac (1617903312671) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1617903312671 : Int) * 1099511627776 = (1617903312671 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G006082P05AtanValue.hi = q11EdgeS002G006082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082P05_exact : edge (q11EdgeS002G006082X - pinnedEdge 5) q11EdgeS002G006082Y = q11EdgeS002G006082P05 := by
  rw [q11EdgeS002G006082P05U_exact]
  exact q11EdgeS002G006082P05AtU_exact

end Li2Lean.P0.Q11Data
end
